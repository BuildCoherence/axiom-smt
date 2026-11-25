use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::congruence::{Congruence, CongruenceError, Witness, WitnessId, WitnessKind};
use crate::encoding::{Literal, TheoryAtom, Variable};
use crate::encoding_check::CheckedEncoding;
use crate::query::QueryCaptureIdentity;
use crate::sat::{
    AssignmentEvent, BacktrackEvent, KernelId, KernelIdentity, LearnedEvent, SatKernel,
};
use crate::term::Term;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TrailError {
    WrongCapture,
    WrongKernel,
    NonemptyKernel,
    OutOfOrder,
    LevelMismatch,
    EventMismatch,
    InvalidBacktrack,
    ConflictPending,
    UnencodedAtom(TheoryAtom),
    Congruence(CongruenceError),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct EventOrigin {
    pub event: AssignmentEvent,
    pub index: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct FrozenPrefix {
    kernel: KernelIdentity,
    capture: QueryCaptureIdentity,
    events: Arc<[AssignmentEvent]>,
}

impl FrozenPrefix {
    #[cfg(test)]
    pub(crate) fn from_live(checked: &CheckedEncoding, kernel: &SatKernel) -> Self {
        Self {
            kernel: kernel.identity(),
            capture: checked.encoding().snapshot().capture_identity(),
            events: Arc::from(kernel.trail()),
        }
    }

    #[cfg(test)]
    pub(crate) fn with_events(&self, events: Vec<AssignmentEvent>) -> Self {
        Self {
            kernel: self.kernel.clone(),
            capture: self.capture.clone(),
            events: Arc::from(events),
        }
    }

    pub(crate) fn events(&self) -> &[AssignmentEvent] {
        &self.events
    }

    pub(crate) fn event(&self, index: usize) -> Option<AssignmentEvent> {
        self.events.get(index).copied()
    }

    pub(crate) fn contains_origin(&self, origin: EventOrigin) -> bool {
        self.event(origin.index) == Some(origin.event)
    }

    pub(crate) fn precedes(&self, origin: EventOrigin, target_index: usize) -> bool {
        origin.index < target_index && self.contains_origin(origin)
    }

    pub(crate) fn same_capture(&self, checked: &CheckedEncoding) -> bool {
        self.capture.same_capture(checked.encoding().snapshot())
    }

    pub(crate) fn same_kernel(&self, kernel: &SatKernel) -> bool {
        self.kernel.same_kernel(&kernel.identity())
    }

    pub(crate) fn kernel_id(&self) -> KernelId {
        self.kernel.id()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OwnedWitness {
    pub witness: Witness,
    pub equality_origin: Option<EventOrigin>,
    pub boolean_origins: Option<(TruthOrigin, TruthOrigin)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TruthOrigin {
    pub term: Term,
    pub value: bool,
    pub origin: EventOrigin,
}

#[derive(Clone, Debug)]
pub(crate) struct FrozenEvidence {
    pub prefix: Arc<FrozenPrefix>,
    pub paths: Vec<Vec<WitnessId>>,
    pub witnesses: Vec<OwnedWitness>,
    pub disequality_origin: Option<EventOrigin>,
    pub truth_origins: Vec<TruthOrigin>,
}

#[derive(Clone, Debug)]
pub(crate) struct EqualityConsequence {
    pub literal: Literal,
    pub evidence: FrozenEvidence,
}

#[derive(Clone, Debug)]
pub(crate) struct EqualityConflict {
    pub subject: ConflictSubject,
    pub detected_at: EventOrigin,
    pub evidence: FrozenEvidence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConflictSubject {
    Equality(TheoryAtom),
    Boolean(Term, Term),
}

#[derive(Clone, Debug, Default)]
pub(crate) struct EqualityUpdate {
    pub conflict: Option<EqualityConflict>,
    pub consequences: Vec<EqualityConsequence>,
}

#[cfg(test)]
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RootTheorySemantics {
    pub(crate) truths: Vec<(Term, bool)>,
    pub(crate) disequalities: Vec<(Term, Term)>,
}

#[derive(Clone, Copy)]
struct Disequality {
    left: Term,
    right: Term,
    event_index: usize,
}

#[derive(Clone, Copy)]
struct TruthAssignment {
    term: Term,
    value: bool,
    event_index: usize,
}

#[derive(Clone, Copy)]
enum PendingConflict {
    Disequality {
        slot: usize,
        detected_at: usize,
    },
    Boolean {
        left: usize,
        right: usize,
        detected_at: usize,
    },
}

struct EqualityState {
    closure: Congruence,
    events: Vec<AssignmentEvent>,
    assigned: HashSet<Literal>,
    frozen_prefix: OnceLock<Arc<FrozenPrefix>>,
    causes: HashMap<WitnessId, usize>,
    boolean_causes: HashMap<WitnessId, (TruthAssignment, TruthAssignment)>,
    boolean_terms: HashMap<Variable, Vec<(Term, bool)>>,
    truths: Vec<TruthAssignment>,
    first_truth: [Option<usize>; 2],
    disequalities: Vec<Disequality>,
    conflict: Option<PendingConflict>,
}

impl EqualityState {
    fn new_impl(
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<CongruenceError>> {
        let mut boolean_terms: HashMap<Variable, Vec<(Term, bool)>> = HashMap::new();
        for (&term, &literal) in &checked.encoding().term_literals {
            poll(control)?;
            boolean_terms
                .entry(literal.variable)
                .or_default()
                .push((term, literal.negated));
        }
        for terms in boolean_terms.values_mut() {
            poll(control)?;
            terms.sort_unstable_by_key(|(term, _)| term.identity_key());
        }
        Ok(Self {
            closure: match control {
                Some(control) => Congruence::from_checked_controlled(checked, control)?,
                None => Congruence::from_checked(checked).map_err(ProducerFailure::Invalid)?,
            },
            events: Vec::new(),
            assigned: HashSet::new(),
            frozen_prefix: OnceLock::new(),
            causes: HashMap::new(),
            boolean_causes: HashMap::new(),
            boolean_terms,
            truths: Vec::new(),
            first_truth: [None; 2],
            disequalities: Vec::new(),
            conflict: None,
        })
    }

    fn apply_impl(
        &mut self,
        event: AssignmentEvent,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<CongruenceError>> {
        poll(control)?;
        let index = self.events.len();
        self.events.push(event);
        self.assigned.insert(event.literal);
        self.frozen_prefix.take();
        if let Variable::Theory(TheoryAtom::Equality(left, right)) = event.literal.variable {
            self.closure.equivalent(left, right)?;
            if event.literal.negated {
                self.disequalities.push(Disequality {
                    left,
                    right,
                    event_index: index,
                });
            } else {
                let report = match control {
                    Some(control) => self.closure.merge_controlled(left, right, control)?,
                    None => self
                        .closure
                        .merge(left, right)
                        .map_err(ProducerFailure::Invalid)?,
                };
                if let Some(witness) = report.explicit {
                    self.causes.insert(witness, index);
                }
            }
        }
        for &(term, negated) in self
            .boolean_terms
            .get(&event.literal.variable)
            .into_iter()
            .flatten()
        {
            poll(control)?;
            let assignment = TruthAssignment {
                term,
                value: event.literal.negated == negated,
                event_index: index,
            };
            let anchor = &mut self.first_truth[usize::from(assignment.value)];
            if let Some(prior_index) = *anchor {
                let prior = self.truths[prior_index];
                if !self.closure.equivalent(prior.term, term)? {
                    let report = match control {
                        Some(control) => self.closure.merge_boolean_controlled(
                            prior.term,
                            term,
                            assignment.value,
                            control,
                        )?,
                        None => self
                            .closure
                            .merge_boolean(prior.term, term, assignment.value)
                            .map_err(ProducerFailure::Invalid)?,
                    };
                    if let Some(witness) = report.explicit {
                        self.boolean_causes.insert(witness, (prior, assignment));
                    }
                }
            }
            anchor.get_or_insert(self.truths.len());
            self.truths.push(assignment);
        }
        self.conflict = None;
        for (slot, pair) in self.disequalities.iter().enumerate() {
            poll(control)?;
            if self.closure.equivalent(pair.left, pair.right)? {
                self.conflict = Some(PendingConflict::Disequality {
                    slot,
                    detected_at: index,
                });
                break;
            }
        }
        if self.conflict.is_none() {
            if let [Some(first), Some(second)] = self.first_truth {
                poll(control)?;
                let (left, right) = if first < second {
                    (first, second)
                } else {
                    (second, first)
                };
                if self
                    .closure
                    .equivalent(self.truths[left].term, self.truths[right].term)?
                {
                    self.conflict = Some(PendingConflict::Boolean {
                        left,
                        right,
                        detected_at: index,
                    });
                }
            }
        }
        Ok(())
    }
}

pub(crate) struct TheoryTrail {
    stopped: Option<StopReason>,
    checked: Arc<CheckedEncoding>,
    kernel: KernelIdentity,
    levels: Vec<usize>,
    state: EqualityState,
}

impl TheoryTrail {
    pub(crate) fn new(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
    ) -> Result<Self, TrailError> {
        uncontrolled(Self::new_impl(checked, kernel, None))
    }

    pub(crate) fn new_controlled(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<TrailError>> {
        Self::new_impl(checked, kernel, Some(control))
    }

    pub(crate) fn from_rebound_root(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        control: Option<&CheckControl>,
    ) -> Result<(Self, EqualityUpdate), ProducerFailure<TrailError>> {
        if !kernel.level_starts().is_empty() {
            return Err(TrailError::NonemptyKernel.into());
        }
        let mut trail = Self::empty_impl(checked, kernel, control)?;
        for index in 0..kernel.trail_len() {
            poll(control)?;
            let event = kernel
                .trail_event_at(index)
                .ok_or(TrailError::EventMismatch)?;
            if event.level != 0 {
                return Err(TrailError::LevelMismatch.into());
            }
            trail.on_assignment_impl(kernel, event, control)?;
        }
        let update = trail.discover_impl(control)?;
        Ok((trail, update))
    }

    pub(crate) fn preflight_rebound_root(
        checked: &CheckedEncoding,
        kernel: &SatKernel,
    ) -> Result<(), TrailError> {
        match Self::preflight_rebound_root_inner(checked, kernel, None) {
            Ok(()) => Ok(()),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled preflight cannot stop"),
        }
    }

    pub(crate) fn preflight_rebound_root_controlled(
        checked: &CheckedEncoding,
        kernel: &SatKernel,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<TrailError>> {
        Self::preflight_rebound_root_inner(checked, kernel, Some(control))
    }

    fn preflight_rebound_root_inner(
        checked: &CheckedEncoding,
        kernel: &SatKernel,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TrailError>> {
        poll(control)?;
        let root_end = kernel
            .level_starts()
            .first()
            .copied()
            .unwrap_or_else(|| kernel.trail_len());
        if root_end > kernel.trail_len() {
            return Err(TrailError::OutOfOrder.into());
        }
        let mut state = EqualityState::new_impl(checked, control).map_err(map_congruence)?;
        for index in 0..root_end {
            poll(control)?;
            let event = kernel
                .trail_event_at(index)
                .ok_or(TrailError::EventMismatch)?;
            if event.level != 0 || event.kernel != kernel.identity().id() {
                return Err(TrailError::LevelMismatch.into());
            }
            if let Variable::Theory(atom) = event.literal.variable {
                if !checked.encoding().theory_atoms().contains(&atom) {
                    return Err(TrailError::UnencodedAtom(atom).into());
                }
            }
            if state.conflict.is_some() {
                return Err(TrailError::ConflictPending.into());
            }
            state.apply_impl(event, control).map_err(map_congruence)?;
        }
        Ok(())
    }

    fn new_impl(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<TrailError>> {
        if kernel.trail_len() != 0 || !kernel.level_starts().is_empty() {
            return Err(TrailError::NonemptyKernel.into());
        }
        Self::empty_impl(checked, kernel, control)
    }

    fn empty_impl(
        checked: Arc<CheckedEncoding>,
        kernel: &SatKernel,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<TrailError>> {
        let identity = kernel.identity();
        if !identity.same_capture(&checked) {
            return Err(TrailError::WrongCapture.into());
        }
        poll(control)?;
        let state = EqualityState::new_impl(&checked, control).map_err(map_congruence)?;
        Ok(Self {
            stopped: None,
            checked,
            kernel: identity,
            levels: Vec::new(),
            state,
        })
    }

    pub(crate) fn checked(&self) -> &CheckedEncoding {
        &self.checked
    }

    pub(crate) fn closure(&self) -> &Congruence {
        assert!(self.stopped.is_none(), "stopped trail must be discarded");
        &self.state.closure
    }

    pub(crate) fn events(&self) -> &[AssignmentEvent] {
        assert!(self.stopped.is_none(), "stopped trail must be discarded");
        &self.state.events
    }

    #[cfg(test)]
    pub(crate) fn root_semantics_for_test(&self) -> RootTheorySemantics {
        let mut truths = self
            .state
            .truths
            .iter()
            .map(|truth| (truth.term, truth.value))
            .collect::<Vec<_>>();
        truths.sort_unstable_by_key(|(term, value)| (term.identity_key(), *value));
        let mut disequalities = self
            .state
            .disequalities
            .iter()
            .map(|pair| (pair.left, pair.right))
            .collect::<Vec<_>>();
        disequalities
            .sort_unstable_by_key(|(left, right)| (left.identity_key(), right.identity_key()));
        RootTheorySemantics {
            truths,
            disequalities,
        }
    }

    pub(crate) fn levels(&self) -> &[usize] {
        assert!(self.stopped.is_none(), "stopped trail must be discarded");
        &self.levels
    }

    fn check_live(&self) -> Result<(), ProducerFailure<TrailError>> {
        match self.stopped {
            Some(reason) => Err(ProducerFailure::Stopped(reason)),
            None => Ok(()),
        }
    }

    fn validate_kernel(&self, kernel: &SatKernel) -> Result<(), TrailError> {
        let identity = kernel.identity();
        if !self.kernel.same_kernel(&identity) {
            return Err(TrailError::WrongKernel);
        }
        if !identity.same_capture(&self.checked) {
            return Err(TrailError::WrongCapture);
        }
        Ok(())
    }

    pub(crate) fn sync_levels(&mut self, kernel: &SatKernel) -> Result<(), TrailError> {
        uncontrolled(self.sync_levels_impl(kernel, None))
    }

    pub(crate) fn sync_levels_controlled(
        &mut self,
        kernel: &SatKernel,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<TrailError>> {
        let result = self.sync_levels_impl(kernel, Some(control));
        self.poison_on_stop(&result);
        result
    }

    fn sync_levels_impl(
        &mut self,
        kernel: &SatKernel,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TrailError>> {
        self.check_live()?;
        self.validate_kernel(kernel)?;
        if self.state.conflict.is_some() {
            return Err(TrailError::ConflictPending.into());
        }
        if !same_kernel_trail(kernel, &self.state.events, control)? {
            return Err(TrailError::OutOfOrder.into());
        }
        let actual = kernel.level_starts();
        if actual.len() < self.levels.len() {
            return Err(TrailError::LevelMismatch.into());
        }
        for (&actual, &recorded) in actual.iter().zip(&self.levels) {
            poll(control)?;
            if actual != recorded {
                return Err(TrailError::LevelMismatch.into());
            }
        }
        for &start in &actual[self.levels.len()..] {
            poll(control)?;
            if start != self.state.events.len() {
                return Err(TrailError::LevelMismatch.into());
            }
        }
        self.levels.extend_from_slice(&actual[self.levels.len()..]);
        Ok(())
    }

    pub(crate) fn on_assignment(
        &mut self,
        kernel: &SatKernel,
        event: AssignmentEvent,
    ) -> Result<EqualityUpdate, TrailError> {
        uncontrolled(self.on_assignment_impl(kernel, event, None))
    }

    pub(crate) fn on_assignment_controlled(
        &mut self,
        kernel: &SatKernel,
        event: AssignmentEvent,
        control: &CheckControl,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        let result = self.on_assignment_impl(kernel, event, Some(control));
        self.poison_on_stop(&result);
        result
    }

    fn on_assignment_impl(
        &mut self,
        kernel: &SatKernel,
        event: AssignmentEvent,
        control: Option<&CheckControl>,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        self.check_live()?;
        self.validate_kernel(kernel)?;
        if self.state.conflict.is_some() {
            return Err(TrailError::ConflictPending.into());
        }
        if !same_slices(kernel.level_starts(), &self.levels, control)? {
            return Err(TrailError::LevelMismatch.into());
        }
        if event.kernel != self.kernel.id() {
            return Err(TrailError::WrongKernel.into());
        }
        let index = self.state.events.len();
        // Unique occurrences survive only with their entire earlier SAT prefix.
        if kernel.trail_len() < index
            || index
                .checked_sub(1)
                .is_some_and(|last| kernel.trail_event_at(last) != Some(self.state.events[last]))
        {
            return Err(TrailError::OutOfOrder.into());
        }
        if kernel.trail_event_at(index) != Some(event) {
            return Err(TrailError::EventMismatch.into());
        }
        if let Variable::Theory(atom) = event.literal.variable {
            if !self.checked.encoding().theory_atoms().contains(&atom) {
                return Err(TrailError::UnencodedAtom(atom).into());
            }
        }
        let relevant = self
            .state
            .boolean_terms
            .contains_key(&event.literal.variable)
            || matches!(
                event.literal.variable,
                Variable::Theory(TheoryAtom::Equality(_, _))
            );
        self.state
            .apply_impl(event, control)
            .map_err(map_congruence)?;
        let update = if relevant {
            self.discover_impl(control)?
        } else {
            EqualityUpdate::default()
        };
        poll(control)?;
        Ok(update)
    }

    pub(crate) fn on_backtrack(
        &mut self,
        kernel: &SatKernel,
        event: &BacktrackEvent,
    ) -> Result<EqualityUpdate, TrailError> {
        uncontrolled(self.on_backtrack_impl(kernel, event, None))
    }

    pub(crate) fn on_backtrack_controlled(
        &mut self,
        kernel: &SatKernel,
        event: &BacktrackEvent,
        control: &CheckControl,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        let result = self.on_backtrack_impl(kernel, event, Some(control));
        self.poison_on_stop(&result);
        result
    }

    fn on_backtrack_impl(
        &mut self,
        kernel: &SatKernel,
        event: &BacktrackEvent,
        control: Option<&CheckControl>,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        self.check_live()?;
        self.validate_kernel(kernel)?;
        if event.level > self.levels.len() || kernel.level() != event.level {
            return Err(TrailError::InvalidBacktrack.into());
        }
        let cut = self.backtrack_cut(event, control)?;
        if !same_slices(kernel.level_starts(), &self.levels[..event.level], control)?
            || !same_kernel_trail(kernel, &self.state.events[..cut], control)?
        {
            return Err(TrailError::InvalidBacktrack.into());
        }
        self.rebuild_to(event.level, cut, control)?;
        self.discover_impl(control)
    }

    pub(crate) fn on_learned(
        &mut self,
        kernel: &SatKernel,
        event: &LearnedEvent,
    ) -> Result<(EqualityUpdate, EqualityUpdate), TrailError> {
        uncontrolled(self.on_learned_impl(kernel, event, None))
    }

    pub(crate) fn on_learned_controlled(
        &mut self,
        kernel: &SatKernel,
        event: &LearnedEvent,
        control: &CheckControl,
    ) -> Result<(EqualityUpdate, EqualityUpdate), ProducerFailure<TrailError>> {
        let result = self.on_learned_impl(kernel, event, Some(control));
        self.poison_on_stop(&result);
        result
    }

    fn on_learned_impl(
        &mut self,
        kernel: &SatKernel,
        event: &LearnedEvent,
        control: Option<&CheckControl>,
    ) -> Result<(EqualityUpdate, EqualityUpdate), ProducerFailure<TrailError>> {
        self.check_live()?;
        self.validate_kernel(kernel)?;
        if event.backjump_level != event.backtrack.level
            || event.backjump_level > self.levels.len()
            || kernel.level() != event.backjump_level
        {
            return Err(TrailError::InvalidBacktrack.into());
        }
        let cut = self.backtrack_cut(&event.backtrack, control)?;
        let Some(uip) = kernel.trail_event_at(cut) else {
            return Err(TrailError::EventMismatch.into());
        };
        if kernel.trail_len() != cut + 1
            || !same_kernel_prefix(kernel, &self.state.events[..cut], control)?
            || !same_slices(
                kernel.level_starts(),
                &self.levels[..event.backjump_level],
                control,
            )?
            || uip.occurrence != event.occurrence
            || uip.level != event.backjump_level
            || uip.reason != Some(event.id)
            || uip.kernel != self.kernel.id()
        {
            return Err(TrailError::InvalidBacktrack.into());
        }
        let reason = match control {
            Some(control) => match kernel.validated_reason_controlled(event.occurrence, control) {
                Ok(reason) => reason,
                Err(ProducerFailure::Invalid(_)) => {
                    return Err(TrailError::InvalidBacktrack.into());
                }
                Err(ProducerFailure::Stopped(reason)) => {
                    return Err(ProducerFailure::Stopped(reason));
                }
            },
            None => kernel
                .validated_reason(event.occurrence)
                .map_err(|_| TrailError::InvalidBacktrack)?,
        };
        if reason.is_none_or(|reason| reason.id() != event.id) {
            return Err(TrailError::InvalidBacktrack.into());
        }
        if let Variable::Theory(atom) = uip.literal.variable {
            if !self.checked.encoding().theory_atoms().contains(&atom) {
                return Err(TrailError::UnencodedAtom(atom).into());
            }
        }
        self.rebuild_to(event.backjump_level, cut, control)?;
        let survivor = self.discover_impl(control)?;
        self.state
            .apply_impl(uip, control)
            .map_err(map_congruence)?;
        Ok((survivor, self.discover_impl(control)?))
    }

    fn backtrack_cut(
        &self,
        event: &BacktrackEvent,
        control: Option<&CheckControl>,
    ) -> Result<usize, ProducerFailure<TrailError>> {
        if event.level > self.levels.len() {
            return Err(TrailError::InvalidBacktrack.into());
        }
        let cut = if event.level == self.levels.len() {
            self.state.events.len()
        } else {
            self.levels[event.level]
        };
        if event.removed.len() != self.state.events.len() - cut {
            return Err(TrailError::InvalidBacktrack.into());
        }
        for (&removed, &actual) in event
            .removed
            .iter()
            .zip(self.state.events[cut..].iter().rev())
        {
            poll(control)?;
            if removed != actual {
                return Err(TrailError::InvalidBacktrack.into());
            }
        }
        Ok(cut)
    }

    fn rebuild_to(
        &mut self,
        level: usize,
        cut: usize,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TrailError>> {
        let mut rebuilt =
            EqualityState::new_impl(&self.checked, control).map_err(map_congruence)?;
        for &survivor in &self.state.events[..cut] {
            poll(control)?;
            if rebuilt.conflict.is_some() {
                return Err(TrailError::InvalidBacktrack.into());
            }
            rebuilt
                .apply_impl(survivor, control)
                .map_err(map_congruence)?;
        }
        self.state = rebuilt;
        self.levels.truncate(level);
        Ok(())
    }

    fn poison_on_stop<T>(&mut self, result: &Result<T, ProducerFailure<TrailError>>) {
        if let Err(ProducerFailure::Stopped(reason)) = result {
            self.stopped = Some(*reason);
        }
    }

    pub(crate) fn discover(&self) -> EqualityUpdate {
        uncontrolled(self.discover_impl(None)).expect("uncontrolled discovery is valid")
    }

    pub(crate) fn discover_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        self.discover_impl(Some(control))
    }

    fn discover_impl(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<EqualityUpdate, ProducerFailure<TrailError>> {
        self.check_live()?;
        poll(control)?;
        if let Some(conflict) = self.state.conflict {
            let (subject, detection_index, left, right, disequality, truths) = match conflict {
                PendingConflict::Disequality { slot, detected_at } => {
                    let pair = self.state.disequalities[slot];
                    (
                        ConflictSubject::Equality(canonical(pair.left, pair.right)),
                        detected_at,
                        pair.left,
                        pair.right,
                        Some(pair.event_index),
                        Vec::new(),
                    )
                }
                PendingConflict::Boolean {
                    left,
                    right,
                    detected_at,
                } => {
                    let first = self.state.truths[left];
                    let second = self.state.truths[right];
                    (
                        ConflictSubject::Boolean(first.term, second.term),
                        detected_at,
                        first.term,
                        second.term,
                        None,
                        vec![self.truth_origin(first), self.truth_origin(second)],
                    )
                }
            };
            let path = self
                .witness_path(left, right, control)?
                .expect("conflicting pair is equivalent");
            let evidence = self.evidence(
                self.freeze_prefix(control)?,
                vec![path],
                disequality,
                truths,
                control,
            )?;
            poll(control)?;
            return Ok(EqualityUpdate {
                conflict: Some(EqualityConflict {
                    subject,
                    detected_at: self.origin(detection_index),
                    evidence,
                }),
                consequences: Vec::new(),
            });
        }

        let mut atoms = Vec::new();
        for &atom in self.checked.encoding().theory_atoms() {
            poll(control)?;
            if matches!(atom, TheoryAtom::Equality(_, _)) {
                atoms.push(atom);
            }
        }
        atoms.sort_unstable_by_key(|atom| match atom {
            TheoryAtom::Equality(left, right) => (left.identity_key(), right.identity_key()),
            TheoryAtom::BooleanApplication(_) => unreachable!(),
        });
        let mut disequality_pairs = None;
        let mut consequences = Vec::new();
        for atom in atoms {
            poll(control)?;
            let TheoryAtom::Equality(left, right) = atom else {
                unreachable!()
            };
            if let Some(path) = self.witness_path(left, right, control)? {
                let literal = Literal {
                    variable: Variable::Theory(atom),
                    negated: false,
                };
                if !self.state.assigned.contains(&literal) {
                    consequences.push(EqualityConsequence {
                        literal,
                        evidence: self.evidence(
                            self.freeze_prefix(control)?,
                            vec![path],
                            None,
                            Vec::new(),
                            control,
                        )?,
                    });
                }
                continue;
            }
            if !self.state.disequalities.is_empty() {
                if disequality_pairs.is_none() {
                    let mut pairs = HashMap::with_capacity(self.state.disequalities.len() * 2);
                    self.index_disequalities(&mut pairs, control)?;
                    disequality_pairs = Some(pairs);
                }
                poll(control)?;
                let key = (
                    self.state
                        .closure
                        .representative(left)
                        .map_err(TrailError::Congruence)?,
                    self.state
                        .closure
                        .representative(right)
                        .map_err(TrailError::Congruence)?,
                );
                if let Some(&(slot, reversed)) = disequality_pairs.as_ref().unwrap().get(&key) {
                    let pair = self.state.disequalities[slot];
                    let (first, second) = if reversed {
                        (pair.right, pair.left)
                    } else {
                        (pair.left, pair.right)
                    };
                    let first_path = self
                        .witness_path(left, first, control)?
                        .expect("matching class has a witness path");
                    let second_path = self
                        .witness_path(right, second, control)?
                        .expect("matching class has a witness path");
                    let literal = Literal {
                        variable: Variable::Theory(atom),
                        negated: true,
                    };
                    if !self.state.assigned.contains(&literal) {
                        consequences.push(EqualityConsequence {
                            literal,
                            evidence: self.evidence(
                                self.freeze_prefix(control)?,
                                vec![first_path, second_path],
                                Some(pair.event_index),
                                Vec::new(),
                                control,
                            )?,
                        });
                    }
                }
            }
        }
        let mut applications = Vec::new();
        for &atom in self.checked.encoding().theory_atoms() {
            poll(control)?;
            if let TheoryAtom::BooleanApplication(term) = atom {
                applications.push(term);
            }
        }
        applications.sort_unstable_by_key(|term| term.identity_key());
        let mut anchors = self.state.first_truth;
        anchors.sort_unstable();
        for term in applications {
            poll(control)?;
            let mut source = None;
            for index in anchors.into_iter().flatten() {
                poll(control)?;
                let truth = self.state.truths[index];
                if self
                    .state
                    .closure
                    .equivalent(term, truth.term)
                    .expect("captured Boolean terms")
                {
                    source = Some(truth);
                    break;
                }
            }
            let Some(source) = source else {
                continue;
            };
            let path = self
                .witness_path(term, source.term, control)?
                .expect("equivalent source");
            let literal = Literal {
                variable: Variable::Theory(TheoryAtom::BooleanApplication(term)),
                negated: !source.value,
            };
            if !self.state.assigned.contains(&literal) {
                consequences.push(EqualityConsequence {
                    literal,
                    evidence: self.evidence(
                        self.freeze_prefix(control)?,
                        vec![path],
                        None,
                        vec![self.truth_origin(source)],
                        control,
                    )?,
                });
            }
        }
        poll(control)?;
        Ok(EqualityUpdate {
            conflict: None,
            consequences,
        })
    }

    fn freeze_prefix(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<Arc<FrozenPrefix>, ProducerFailure<TrailError>> {
        poll(control)?;
        if let Some(prefix) = self.state.frozen_prefix.get() {
            return Ok(Arc::clone(prefix));
        }
        let mut events = Vec::with_capacity(self.state.events.len());
        for &event in &self.state.events {
            poll(control)?;
            events.push(event);
        }
        let prefix = Arc::new(FrozenPrefix {
            kernel: self.kernel.clone(),
            capture: self.checked.encoding().snapshot().capture_identity(),
            events: Arc::from(events),
        });
        let _ = self.state.frozen_prefix.set(Arc::clone(&prefix));
        Ok(prefix)
    }

    fn index_disequalities(
        &self,
        pairs: &mut HashMap<(Term, Term), (usize, bool)>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TrailError>> {
        for (slot, pair) in self.state.disequalities.iter().enumerate() {
            poll(control)?;
            let first = self
                .state
                .closure
                .representative(pair.left)
                .map_err(TrailError::Congruence)?;
            let second = self
                .state
                .closure
                .representative(pair.right)
                .map_err(TrailError::Congruence)?;
            for (key, reversed) in [((first, second), false), ((second, first), true)] {
                poll(control)?;
                pairs.entry(key).or_insert((slot, reversed));
            }
        }
        Ok(())
    }

    fn witness_path(
        &self,
        left: Term,
        right: Term,
        control: Option<&CheckControl>,
    ) -> Result<Option<Vec<WitnessId>>, ProducerFailure<TrailError>> {
        match control {
            Some(control) => self
                .state
                .closure
                .witness_path_controlled(left, right, control)
                .map_err(map_congruence),
            None => self
                .state
                .closure
                .witness_path(left, right)
                .map_err(|error| ProducerFailure::Invalid(TrailError::Congruence(error))),
        }
    }

    fn origin(&self, index: usize) -> EventOrigin {
        EventOrigin {
            event: self.state.events[index],
            index,
        }
    }

    fn truth_origin(&self, truth: TruthAssignment) -> TruthOrigin {
        TruthOrigin {
            term: truth.term,
            value: truth.value,
            origin: self.origin(truth.event_index),
        }
    }

    fn evidence(
        &self,
        prefix: Arc<FrozenPrefix>,
        paths: Vec<Vec<WitnessId>>,
        disequality: Option<usize>,
        truths: Vec<TruthOrigin>,
        control: Option<&CheckControl>,
    ) -> Result<FrozenEvidence, ProducerFailure<TrailError>> {
        let mut required = HashSet::new();
        for path in &paths {
            poll(control)?;
            for &id in path {
                poll(control)?;
                required.insert(id);
            }
        }
        let mut pending: Vec<WitnessId> = required.iter().copied().collect();
        while let Some(id) = pending.pop() {
            poll(control)?;
            let witness = self.state.closure.witness(id).expect("current witness");
            if let WitnessKind::Congruence { arguments, .. } = &witness.kind {
                for argument in arguments {
                    poll(control)?;
                    for &prior in &argument.prior_path {
                        poll(control)?;
                        if required.insert(prior) {
                            pending.push(prior);
                        }
                    }
                }
            }
        }
        let mut witnesses = Vec::new();
        for witness in self.state.closure.witnesses() {
            poll(control)?;
            if required.contains(&witness.id) {
                witnesses.push(OwnedWitness {
                    witness: witness.clone(),
                    equality_origin: self
                        .state
                        .causes
                        .get(&witness.id)
                        .copied()
                        .map(|index| self.origin(index)),
                    boolean_origins: self
                        .state
                        .boolean_causes
                        .get(&witness.id)
                        .map(|&(left, right)| (self.truth_origin(left), self.truth_origin(right))),
                });
            }
        }
        Ok(FrozenEvidence {
            prefix,
            paths,
            witnesses,
            disequality_origin: disequality.map(|index| self.origin(index)),
            truth_origins: truths,
        })
    }
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

fn uncontrolled<T, E>(result: Result<T, ProducerFailure<E>>) -> Result<T, E> {
    match result {
        Ok(value) => Ok(value),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => {
            unreachable!("uncontrolled theory operation cannot stop")
        }
    }
}

fn map_congruence(error: ProducerFailure<CongruenceError>) -> ProducerFailure<TrailError> {
    match error {
        ProducerFailure::Invalid(error) => ProducerFailure::Invalid(TrailError::Congruence(error)),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

fn same_slices<T: Eq>(
    left: &[T],
    right: &[T],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<TrailError>> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_kernel_prefix(
    kernel: &SatKernel,
    expected: &[AssignmentEvent],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<TrailError>> {
    if kernel.trail_len() < expected.len() {
        return Ok(false);
    }
    for (index, &event) in expected.iter().enumerate() {
        poll(control)?;
        if kernel.trail_event_at(index) != Some(event) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_kernel_trail(
    kernel: &SatKernel,
    expected: &[AssignmentEvent],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<TrailError>> {
    if kernel.trail_len() != expected.len() {
        return Ok(false);
    }
    same_kernel_prefix(kernel, expected, control)
}

fn canonical(left: Term, right: Term) -> TheoryAtom {
    if left.identity_key() <= right.identity_key() {
        TheoryAtom::Equality(left, right)
    } else {
        TheoryAtom::Equality(right, left)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "proofs")]
    use crate::conflict::ProofStore;
    use crate::encoding::Encoding;
    use crate::encoding_check::check;
    use crate::query::{CancellationToken, CheckLimits, QuerySnapshot};
    #[cfg(feature = "proofs")]
    use crate::query::{ProofMode, SessionConfig};
    use crate::session::Session;
    use crate::term::{Declaration, Operator, Sort};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    fn constant(session: &mut Session, name: &str, sort: Sort) -> Term {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn checked(session: &mut Session) -> Arc<CheckedEncoding> {
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::new(check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap())
    }

    fn equality(session: &mut Session, left: Term, right: Term) -> Term {
        session.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn literal(checked: &CheckedEncoding, term: Term, negated: bool) -> Literal {
        let mut result = checked.encoding().term_literal(term).unwrap();
        result.negated = negated;
        result
    }

    fn assign(trail: &mut TheoryTrail, kernel: &mut SatKernel, literal: Literal) -> EqualityUpdate {
        kernel.assign_decision(literal).unwrap();
        let event = *kernel.trail().last().unwrap();
        trail.on_assignment(kernel, event).unwrap()
    }

    fn new_level(trail: &mut TheoryTrail, kernel: &mut SatKernel) {
        kernel.new_level();
        trail.sync_levels(kernel).unwrap();
    }

    fn stopping_control(limit: usize, polls: Rc<Cell<usize>>) -> CheckControl {
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(limit as u64)),
                ..CheckLimits::default()
            },
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                Duration::from_nanos(count as u64)
            },
        )
    }

    #[test]
    fn frozen_discovery_preserves_exact_prefix_after_append_and_replacement() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        let ac = equality(&mut session, a, c);
        for term in [ab, bc, ac] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let update = assign(&mut trail, &mut kernel, literal(&checked, bc, false));
        let consequence = update
            .consequences
            .into_iter()
            .find(|claim| claim.literal == literal(&checked, ac, false))
            .unwrap();
        let frozen = consequence.evidence.prefix.events().to_vec();
        let rediscovered = trail.discover();
        let repeated = rediscovered
            .consequences
            .iter()
            .find(|claim| claim.literal == consequence.literal)
            .unwrap();
        assert_eq!(repeated.evidence.prefix.events(), frozen);
        assert!(Arc::ptr_eq(
            &repeated.evidence.prefix,
            &consequence.evidence.prefix
        ));
        let update = assign(&mut trail, &mut kernel, consequence.literal);
        assert!(update
            .consequences
            .iter()
            .all(|claim| claim.literal != consequence.literal));
        assert_eq!(consequence.evidence.prefix.events(), frozen);
        assert_eq!(consequence.evidence.prefix.event(frozen.len()), None);
        crate::theory_check::check_evidence(Arc::clone(&checked), &kernel, &consequence.evidence)
            .unwrap();

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, true));
        let update = assign(&mut trail, &mut kernel, literal(&checked, bc, false));
        assert!(update
            .consequences
            .iter()
            .any(|claim| claim.literal == literal(&checked, ac, true)));
        assert_eq!(consequence.evidence.prefix.events(), frozen);
        assert!(crate::theory_check::check_evidence(
            Arc::clone(&checked),
            &kernel,
            &consequence.evidence
        )
        .is_err());
    }

    #[test]
    fn assignment_delivery_rejects_undelivered_replacement_prefix() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let terms: Vec<_> = (0..3)
            .map(|index| {
                let term = constant(&mut session, &format!("p{index}"), bool_sort);
                session.assert(term, None).unwrap();
                term
            })
            .collect();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        for &term in &terms[..2] {
            assign(&mut trail, &mut kernel, literal(&checked, term, false));
        }
        let prior = trail.events().to_vec();
        kernel.backtrack_to(0).unwrap();
        kernel.new_level();
        for &term in &terms {
            kernel
                .assign_decision(literal(&checked, term, false))
                .unwrap();
        }
        assert_eq!(kernel.level_starts(), trail.levels());
        assert_eq!(kernel.trail_event_at(1).unwrap().literal, prior[1].literal);
        assert_ne!(
            kernel.trail_event_at(1).unwrap().occurrence,
            prior[1].occurrence
        );
        assert_eq!(
            trail
                .on_assignment(&kernel, kernel.trail_event_at(2).unwrap())
                .unwrap_err(),
            TrailError::OutOfOrder
        );
        assert_eq!(trail.events(), prior);
    }

    #[test]
    fn controlled_evidence_freeze_polls_each_event_and_cached_snapshot() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let terms: Vec<_> = (0..4)
            .map(|index| {
                let term = constant(&mut session, &format!("p{index}"), bool_sort);
                session.assert(term, None).unwrap();
                term
            })
            .collect();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        for term in terms {
            assign(&mut trail, &mut kernel, literal(&checked, term, false));
        }
        let polls = Rc::new(Cell::new(0));
        let stop = stopping_control(3, Rc::clone(&polls));
        assert!(matches!(
            trail.freeze_prefix(Some(&stop)),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(polls.get(), 3);
        assert!(trail.state.frozen_prefix.get().is_none());
        let prefix = trail.freeze_prefix(None).unwrap();
        assert_eq!(prefix.events(), trail.events());
        assert!(matches!(
            trail.freeze_prefix(Some(&stop)),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        let token = CancellationToken::new();
        token.cancel();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert!(matches!(
            trail.freeze_prefix(Some(&control)),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
    }

    fn original_equality_scan(trail: &TheoryTrail) -> Vec<EqualityConsequence> {
        let mut atoms: Vec<_> = trail
            .checked
            .encoding()
            .theory_atoms()
            .iter()
            .copied()
            .filter(|atom| matches!(atom, TheoryAtom::Equality(_, _)))
            .collect();
        atoms.sort_unstable_by_key(|atom| match atom {
            TheoryAtom::Equality(left, right) => (left.identity_key(), right.identity_key()),
            TheoryAtom::BooleanApplication(_) => unreachable!(),
        });
        let prefix = Arc::new(FrozenPrefix {
            kernel: trail.kernel.clone(),
            capture: trail.checked.encoding().snapshot().capture_identity(),
            events: Arc::from(trail.state.events.clone()),
        });
        let assigned: HashSet<_> = trail.events().iter().map(|event| event.literal).collect();
        let snapshot = trail.checked.encoding().snapshot();
        let mut expected = Vec::new();
        for atom in atoms {
            let TheoryAtom::Equality(left, right) = atom else {
                unreachable!()
            };
            if let Some(path) = trail.closure().witness_path(left, right).unwrap() {
                let literal = Literal {
                    variable: Variable::Theory(atom),
                    negated: false,
                };
                if !assigned.contains(&literal) {
                    expected.push(EqualityConsequence {
                        literal,
                        evidence: trail
                            .evidence(Arc::clone(&prefix), vec![path], None, Vec::new(), None)
                            .unwrap(),
                    });
                }
                continue;
            }
            let sort = snapshot.term(left).unwrap().sort;
            'pairs: for pair in &trail.state.disequalities {
                if snapshot.term(pair.left).unwrap().sort != sort {
                    continue;
                }
                for (first, second) in [(pair.left, pair.right), (pair.right, pair.left)] {
                    let Some(first_path) = trail.closure().witness_path(left, first).unwrap()
                    else {
                        continue;
                    };
                    let Some(second_path) = trail.closure().witness_path(right, second).unwrap()
                    else {
                        continue;
                    };
                    let literal = Literal {
                        variable: Variable::Theory(atom),
                        negated: true,
                    };
                    if !assigned.contains(&literal) {
                        expected.push(EqualityConsequence {
                            literal,
                            evidence: trail
                                .evidence(
                                    Arc::clone(&prefix),
                                    vec![first_path, second_path],
                                    Some(pair.event_index),
                                    Vec::new(),
                                    None,
                                )
                                .unwrap(),
                        });
                    }
                    break 'pairs;
                }
            }
        }
        expected
    }

    fn assert_original_equality_scan(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        trail: &TheoryTrail,
        update: &EqualityUpdate,
    ) {
        assert_original_equality_scan_with_reason(checked, kernel, trail, update, true);
    }

    fn assert_original_equality_scan_with_reason(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        trail: &TheoryTrail,
        update: &EqualityUpdate,
        authenticate: bool,
    ) {
        assert!(update.conflict.is_none());
        let expected = original_equality_scan(trail);
        assert_eq!(update.consequences.len(), expected.len());
        for (actual, expected) in update.consequences.iter().zip(expected) {
            assert_eq!(actual.literal, expected.literal);
            assert_eq!(
                actual.evidence.prefix.events(),
                expected.evidence.prefix.events()
            );
            assert_eq!(actual.evidence.paths, expected.evidence.paths);
            assert_eq!(actual.evidence.witnesses, expected.evidence.witnesses);
            assert_eq!(
                actual.evidence.disequality_origin,
                expected.evidence.disequality_origin
            );
            assert_eq!(
                actual.evidence.truth_origins,
                expected.evidence.truth_origins
            );
            if authenticate {
                let token = crate::theory_check::check_evidence(
                    Arc::clone(checked),
                    kernel,
                    &actual.evidence,
                )
                .unwrap();
                assert!(token.matches_source(&actual.evidence));
            }
        }
    }

    #[test]
    fn indexed_disequalities_match_original_order_and_evidence_across_replay() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let d = constant(&mut session, "d", u);
        let x = constant(&mut session, "x", v);
        let y = constant(&mut session, "y", v);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fc = session.apply(f, &[c]).unwrap();
        let ab = equality(&mut session, a, b);
        let cd = equality(&mut session, c, d);
        let ac = equality(&mut session, a, c);
        let bd = equality(&mut session, b, d);
        let ad = equality(&mut session, a, d);
        let bc = equality(&mut session, b, c);
        let xy = equality(&mut session, x, y);
        let fac = equality(&mut session, fa, fc);
        let fab = equality(&mut session, fa, b);
        let fcb = equality(&mut session, fc, b);
        for atom in [ab, cd, ac, bd, ad, bc, xy, fac, fab, fcb] {
            session.assert(atom, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assert_original_equality_scan(&checked, &kernel, &trail, &trail.discover());
        for (atom, negated) in [(xy, true), (cd, true), (ab, true), (fab, true), (ac, false)] {
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, atom, negated));
            assert_original_equality_scan(&checked, &kernel, &trail, &update);
        }
        let update = trail.discover();
        let inferred = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, fcb, true))
            .unwrap();
        assert_eq!(inferred.evidence.disequality_origin.unwrap().index, 3);
        let reversed = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, bc, true))
            .unwrap();
        assert_eq!(reversed.evidence.disequality_origin.unwrap().index, 2);
        assert!(reversed.evidence.paths[0].is_empty());
        assert!(!reversed.evidence.paths[1].is_empty());
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, bd, false));
        assert_original_equality_scan(&checked, &kernel, &trail, &update);
        let inferred = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, ad, true))
            .unwrap();
        assert_eq!(inferred.evidence.disequality_origin.unwrap().index, 1);
        let full_polls = Rc::new(Cell::new(0));
        let full = stopping_control(usize::MAX, Rc::clone(&full_polls));
        assert!(trail.discover_controlled(&full).is_ok());
        let cutoff = full_polls.get() - 1;
        let stopped_polls = Rc::new(Cell::new(0));
        let stopped = stopping_control(cutoff, Rc::clone(&stopped_polls));
        assert!(matches!(
            trail.discover_controlled(&stopped),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(stopped_polls.get(), cutoff);
        assert_original_equality_scan(&checked, &kernel, &trail, &trail.discover());
        let removed = kernel.backtrack_to(4).unwrap();
        let update = trail.on_backtrack(&kernel, &removed).unwrap();
        assert_original_equality_scan(&checked, &kernel, &trail, &update);
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, bd, false));
        assert_original_equality_scan(&checked, &kernel, &trail, &update);
        let inferred = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, ad, true))
            .unwrap();
        assert_eq!(inferred.evidence.disequality_origin.unwrap().index, 2);
    }

    #[test]
    fn stopped_partial_disequality_index_replays_with_original_evidence() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let ab = equality(&mut session, a, b);
        let ac = equality(&mut session, a, c);
        let bc = equality(&mut session, b, c);
        for atom in [ab, ac, bc] {
            session.assert(atom, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, true));
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ac, false));
        assert_eq!(trail.state.disequalities.len(), 1);

        let mut partial = HashMap::new();
        let polls = Rc::new(Cell::new(0));
        let cancellation = CancellationToken::new();
        let signal = cancellation.clone();
        let observed = Rc::clone(&polls);
        let stop = CheckControl::with_test_clock(
            &CheckLimits {
                cancellation: Some(cancellation),
                timeout: Some(Duration::MAX),
            },
            move || {
                let count = observed.get() + 1;
                observed.set(count);
                if count == 2 {
                    signal.cancel();
                }
                Duration::ZERO
            },
        );
        assert!(matches!(
            trail.index_disequalities(&mut partial, Some(&stop)),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert_eq!(polls.get(), 2);
        let first = trail.closure().representative(a).unwrap();
        let second = trail.closure().representative(b).unwrap();
        assert_ne!(first, second);
        assert_eq!(partial.get(&(first, second)), Some(&(0, false)));
        assert!(!partial.contains_key(&(second, first)));

        let fresh = CheckControl::new(&CheckLimits::default());
        let update = trail.discover_controlled(&fresh).unwrap();
        assert_original_equality_scan(&checked, &kernel, &trail, &update);
        assert!(update
            .consequences
            .iter()
            .any(|item| item.literal == literal(&checked, bc, true)));
    }

    #[test]
    fn rebound_root_disequality_matches_original_scan() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let ab = equality(&mut session, a, b);
        let ac = equality(&mut session, a, c);
        let bc = equality(&mut session, b, c);
        for atom in [ab, ac, bc] {
            session.assert(atom, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(90),
            vec![literal(&checked, ab, true)],
        );
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(91),
            vec![literal(&checked, ac, false)],
        );
        assert!(matches!(
            kernel.propagate(),
            crate::sat::Propagation::FixedPoint
        ));
        let (trail, update) =
            TheoryTrail::from_rebound_root(Arc::clone(&checked), &kernel, None).unwrap();
        assert_original_equality_scan_with_reason(&checked, &kernel, &trail, &update, false);
        assert!(update
            .consequences
            .iter()
            .any(|item| item.literal == literal(&checked, bc, true)));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn indexed_reverse_disequality_authenticates_with_proofs() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let ab = equality(&mut session, a, b);
        let ac = equality(&mut session, a, c);
        let bc = equality(&mut session, b, c);
        for atom in [ab, ac, bc] {
            session.assert(atom, None).unwrap();
        }
        let checked = checked(&mut session);
        let proofs = ProofStore::new(&checked).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, true));
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ac, false));
        assert_original_equality_scan(&checked, &kernel, &trail, &update);
        let consequence = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, bc, true))
            .unwrap();
        let token = crate::theory_check::check_evidence_with_proofs(
            Arc::clone(&checked),
            &kernel,
            &consequence.evidence,
            &proofs,
        )
        .unwrap();
        assert_eq!(
            token
                .premises()
                .iter()
                .map(|premise| premise.origin().index)
                .collect::<Vec<_>>(),
            vec![0, 1]
        );
        let clause = crate::theory_clause::derive_consequence(token, consequence).unwrap();
        clause.check_certificate().unwrap();
    }

    #[test]
    fn controlled_replay_and_discovery_poll_existing_work() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut equalities = Vec::new();
        for index in 0..4 {
            let left = constant(&mut session, &format!("left{index}"), sort);
            let right = constant(&mut session, &format!("right{index}"), sort);
            let atom = equality(&mut session, left, right);
            session.assert(atom, None).unwrap();
            equalities.push(atom);
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        for atom in equalities {
            new_level(&mut trail, &mut kernel);
            assign(&mut trail, &mut kernel, literal(&checked, atom, false));
        }
        assert_eq!(trail.events().len(), 4);

        let freeze_polls = Rc::new(Cell::new(0));
        let freeze_stop = stopping_control(3, Rc::clone(&freeze_polls));
        assert!(matches!(
            trail.discover_controlled(&freeze_stop),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(freeze_polls.get(), 3);
        assert!(trail
            .discover_controlled(&CheckControl::new(&CheckLimits::default()))
            .is_ok());

        let replay_polls = Rc::new(Cell::new(0));
        let replay_stop = stopping_control(3, Rc::clone(&replay_polls));
        assert!(matches!(
            trail.sync_levels_controlled(&kernel, &replay_stop),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(replay_polls.get(), 3);
        assert_eq!(trail.stopped, Some(StopReason::TimedOut));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| trail.events())).is_err());
        assert!(std::ptr::eq(trail.checked(), checked.as_ref()));
        assert!(matches!(
            trail.sync_levels_controlled(&kernel, &CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
    }

    #[test]
    fn controlled_assignment_stop_discards_trail_and_fresh_replay_finds_conflict() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let fab = equality(&mut session, fa, fb);
        session.assert(ab, None).unwrap();
        session.assert(fab, None).unwrap();
        let checked = checked(&mut session);
        let mut found = false;
        for limit in 1..100 {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            new_level(&mut trail, &mut kernel);
            assign(&mut trail, &mut kernel, literal(&checked, fab, true));
            new_level(&mut trail, &mut kernel);
            kernel
                .assign_decision(literal(&checked, ab, false))
                .unwrap();
            let event = *kernel.trail().last().unwrap();
            let polls = Rc::new(Cell::new(0));
            let control = stopping_control(limit, Rc::clone(&polls));
            let result = trail.on_assignment_controlled(&kernel, event, &control);
            if matches!(result, Err(ProducerFailure::Stopped(StopReason::TimedOut)))
                && trail.state.events.len() == 2
                && matches!(
                    trail
                        .state
                        .closure
                        .stable_partition_controlled(&CheckControl::new(&CheckLimits::default())),
                    Err(ProducerFailure::Stopped(StopReason::TimedOut))
                )
            {
                assert_eq!(trail.stopped, Some(StopReason::TimedOut));
                assert!(
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| trail.events()))
                        .is_err()
                );
                assert!(matches!(
                    trail.on_assignment_controlled(
                        &kernel,
                        event,
                        &CheckControl::new(&CheckLimits::default())
                    ),
                    Err(ProducerFailure::Stopped(StopReason::TimedOut))
                ));
                assert!(polls.get() > 1);
                found = true;
                break;
            }
        }
        assert!(
            found,
            "no stop observed after equality event entered closure"
        );

        let mut kernel = SatKernel::new(&checked);
        let mut fresh = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut fresh, &mut kernel);
        assign(&mut fresh, &mut kernel, literal(&checked, fab, true));
        new_level(&mut fresh, &mut kernel);
        let update = assign(&mut fresh, &mut kernel, literal(&checked, ab, false));
        assert!(update.conflict.is_some());
        assert_eq!(fresh.events().len(), 2);

        let expired = stopping_control(1, Rc::new(Cell::new(0)));
        let mut invalid =
            TheoryTrail::new(Arc::clone(&checked), &SatKernel::new(&checked)).unwrap();
        let empty = SatKernel::new(&checked);
        assert!(matches!(
            invalid.on_assignment_controlled(&empty, fresh.events()[1], &expired),
            Err(ProducerFailure::Invalid(TrailError::WrongKernel))
        ));
    }

    #[test]
    fn controlled_discovery_stops_inside_frozen_witness_dependencies() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let g = session.declare("g", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let gfa = session.apply(g, &[fa]).unwrap();
        let gfb = session.apply(g, &[fb]).unwrap();
        let ab = equality(&mut session, a, b);
        let gfab = equality(&mut session, gfa, gfb);
        session.assert(ab, None).unwrap();
        session.assert(gfab, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, gfab, true));
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));

        let path_polls = Rc::new(Cell::new(0));
        let unlimited = stopping_control(usize::MAX, Rc::clone(&path_polls));
        trail
            .closure()
            .witness_path_controlled(gfa, gfb, &unlimited)
            .unwrap()
            .unwrap();
        let limit = 1 + path_polls.get() + 5;
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(limit, Rc::clone(&polls));
        assert!(matches!(
            trail.discover_controlled(&control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(polls.get(), limit);
        let complete = trail.discover();
        let witnesses = &complete.conflict.unwrap().evidence.witnesses;
        assert!(witnesses.len() >= 3);
        assert!(witnesses
            .iter()
            .any(|step| matches!(step.witness.kind, WitnessKind::Explicit)));
    }

    #[test]
    fn controlled_backtrack_stop_during_survivor_replay_discards_trail() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        session.assert(ab, None).unwrap();
        session.assert(bc, None).unwrap();
        let checked = checked(&mut session);

        let constructor_polls = Rc::new(Cell::new(0));
        let unlimited = stopping_control(usize::MAX, Rc::clone(&constructor_polls));
        EqualityState::new_impl(&checked, Some(&unlimited)).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, bc, false));
        let backtrack = kernel.backtrack_to(1).unwrap();
        assert_eq!(backtrack.removed.len(), 1);
        let survivor_count = 1;
        let limit = backtrack.removed.len() + survivor_count + constructor_polls.get() + 5;
        let replay_polls = Rc::new(Cell::new(0));
        let control = stopping_control(limit, Rc::clone(&replay_polls));
        assert!(matches!(
            trail.on_backtrack_controlled(&kernel, &backtrack, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(replay_polls.get(), limit);
        assert_eq!(trail.state.events.len(), 2);
        assert_eq!(trail.stopped, Some(StopReason::TimedOut));

        let mut fresh_kernel = SatKernel::new(&checked);
        let mut fresh = TheoryTrail::new(Arc::clone(&checked), &fresh_kernel).unwrap();
        new_level(&mut fresh, &mut fresh_kernel);
        assign(&mut fresh, &mut fresh_kernel, literal(&checked, ab, false));
        new_level(&mut fresh, &mut fresh_kernel);
        assign(&mut fresh, &mut fresh_kernel, literal(&checked, bc, false));
        let fresh_backtrack = fresh_kernel.backtrack_to(1).unwrap();
        fresh.on_backtrack(&fresh_kernel, &fresh_backtrack).unwrap();
        assert_eq!(fresh.events().len(), 1);
        assert_eq!(fresh.closure().equivalent(a, b), Ok(true));
        assert_eq!(fresh.closure().equivalent(a, c), Ok(false));
    }

    #[test]
    fn conflict_evidence_survives_rebuild_and_reassignment() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let g = session.declare("g", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let gfa = session.apply(g, &[fa]).unwrap();
        let gfb = session.apply(g, &[fb]).unwrap();
        let ab = equality(&mut session, a, b);
        let fab = equality(&mut session, fa, fb);
        let gfab = equality(&mut session, gfa, gfb);
        session.assert(ab, None).unwrap();
        session.assert(fab, None).unwrap();
        session.assert(gfab, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();

        new_level(&mut trail, &mut kernel);
        let negative = literal(&checked, gfab, true);
        let first = assign(&mut trail, &mut kernel, negative);
        assert!(first.conflict.is_none());
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let conflict = update.conflict.unwrap();
        assert_eq!(
            conflict.subject,
            ConflictSubject::Equality(canonical(gfa, gfb))
        );
        assert_eq!(conflict.detected_at.index, 1);
        let origin = conflict.evidence.disequality_origin.unwrap();
        assert_eq!(origin.index, 0);
        assert_eq!(origin.event.literal, negative);
        assert!(conflict.evidence.prefix.contains_origin(origin));
        assert!(conflict.evidence.prefix.precedes(origin, 1));
        assert!(!conflict.evidence.prefix.precedes(origin, 0));
        assert!(!conflict
            .evidence
            .prefix
            .contains_origin(EventOrigin { index: 1, ..origin }));
        let explicit: Vec<_> = conflict
            .evidence
            .witnesses
            .iter()
            .filter_map(|step| step.equality_origin)
            .collect();
        assert_eq!(explicit.len(), 1);
        assert_eq!(explicit[0].index, 1);
        assert!(conflict.evidence.prefix.contains_origin(explicit[0]));
        assert_eq!(
            conflict
                .evidence
                .witnesses
                .iter()
                .filter(|step| matches!(step.witness.kind, WitnessKind::Congruence { .. }))
                .count(),
            2
        );
        assert!(matches!(
            trail.on_assignment(&kernel, conflict.detected_at.event),
            Err(TrailError::ConflictPending)
        ));
        let removed = kernel.backtrack_to(0).unwrap();
        assert!(trail
            .on_backtrack(&kernel, &removed)
            .unwrap()
            .conflict
            .is_none());
        assert_eq!(trail.closure().equivalent(gfa, gfb), Ok(false));
        assert_eq!(trail.events().len(), 0);
        assert_eq!(conflict.evidence.prefix.events().len(), 2);
        assert!(conflict.evidence.prefix.same_kernel(&kernel));
        assert!(conflict.evidence.prefix.same_capture(&checked));

        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, negative);
        assert_ne!(origin.event.occurrence, trail.events()[0].occurrence);
        assert!(matches!(
            trail.on_assignment(&kernel, origin.event),
            Err(TrailError::EventMismatch)
        ));
    }

    #[test]
    fn injected_early_root_theory_conflict_cannot_leave_partial_replay_ready() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let f = session.declare("f", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let fab = equality(&mut session, fa, fb);
        let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let fab_or_p = session.construct(Operator::Or, &[fab, p]).unwrap();
        session.assert(ab, None).unwrap();
        session.assert(fab_or_p, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(90),
            vec![literal(&checked, ab, false)],
        );
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(91),
            vec![literal(&checked, fab, true)],
        );
        assert!(matches!(
            kernel.propagate(),
            crate::sat::Propagation::FixedPoint
        ));
        assert_eq!(kernel.trail_len(), 2);
        let (trail, update) =
            TheoryTrail::from_rebound_root(Arc::clone(&checked), &kernel, None).unwrap();
        assert_eq!(trail.events(), kernel.trail());
        assert!(update.conflict.is_some());

        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(92),
            vec![literal(&checked, p, false)],
        );
        assert!(matches!(
            kernel.propagate(),
            crate::sat::Propagation::FixedPoint
        ));
        assert!(kernel.trail_len() > 2);
        assert_eq!(
            TheoryTrail::preflight_rebound_root(&checked, &kernel),
            Err(TrailError::ConflictPending)
        );
        assert!(matches!(
            TheoryTrail::from_rebound_root(Arc::clone(&checked), &kernel, None),
            Err(ProducerFailure::Invalid(TrailError::ConflictPending))
        ));
    }

    #[test]
    fn controlled_root_preflight_stops_inside_event_reconstruction() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let first = constant(&mut session, "root0", sort);
        let equalities: Vec<_> = (1..40)
            .map(|index| {
                let other = constant(&mut session, &format!("root{index}"), sort);
                let equal = equality(&mut session, first, other);
                session.assert(equal, None).unwrap();
                equal
            })
            .collect();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        for (index, &term) in equalities.iter().enumerate() {
            kernel.insert_test_clause(
                crate::sat::SatClauseId::Learned(index as u64),
                vec![literal(&checked, term, false)],
            );
        }
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        assert_eq!(kernel.trail_len(), equalities.len());
        let calls = Rc::new(Cell::new(0));
        let control = stopping_control(50, Rc::clone(&calls));
        assert_eq!(
            TheoryTrail::preflight_rebound_root_controlled(&checked, &kernel, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 50);
        assert_eq!(
            TheoryTrail::preflight_rebound_root(&checked, &kernel),
            Ok(())
        );
    }

    #[test]
    fn reflexive_false_and_reversed_negative_inference() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let aa = equality(&mut session, a, a);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        let ac = equality(&mut session, a, c);
        for term in [aa, ab, bc, ac] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assert!(trail.discover().consequences.iter().any(|consequence| {
            consequence.literal == literal(&checked, aa, false)
                && consequence.evidence.prefix.events().is_empty()
        }));
        new_level(&mut trail, &mut kernel);
        let conflict = assign(&mut trail, &mut kernel, literal(&checked, aa, true))
            .conflict
            .unwrap();
        assert!(conflict.evidence.paths[0].is_empty());
        assert_eq!(conflict.evidence.disequality_origin.unwrap().index, 0);
        let removed = kernel.backtrack_to(0).unwrap();
        let restored = trail.on_backtrack(&kernel, &removed).unwrap();
        assert!(restored
            .consequences
            .iter()
            .any(|item| item.literal == literal(&checked, aa, false)));

        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, bc, true));
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        assert!(!update
            .consequences
            .iter()
            .any(|item| item.literal == literal(&checked, ab, false)));
        let inferred = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, ac, true))
            .unwrap();
        assert_eq!(inferred.evidence.paths.len(), 2);
        assert_eq!(inferred.evidence.disequality_origin.unwrap().index, 0);
        assert!(inferred.evidence.paths.iter().any(|path| !path.is_empty()));
        assert!(update.conflict.is_none());
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, bc, true));
        new_level(&mut trail, &mut kernel);
        let reversed = assign(&mut trail, &mut kernel, literal(&checked, ac, false));
        assert!(!reversed
            .consequences
            .iter()
            .any(|item| item.literal == literal(&checked, ac, false)));
        let inferred = reversed
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, ab, true))
            .unwrap();
        assert_eq!(inferred.evidence.paths.len(), 2);
        assert_eq!(inferred.evidence.disequality_origin.unwrap().index, 0);
    }

    #[test]
    fn rebound_root_filters_only_assigned_equalities() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        let ac = equality(&mut session, a, c);
        for term in [ab, bc, ac] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(90),
            vec![literal(&checked, ab, false)],
        );
        kernel.insert_test_clause(
            crate::sat::SatClauseId::Learned(91),
            vec![literal(&checked, bc, false)],
        );
        assert!(matches!(
            kernel.propagate(),
            crate::sat::Propagation::FixedPoint
        ));
        let (trail, update) =
            TheoryTrail::from_rebound_root(Arc::clone(&checked), &kernel, None).unwrap();
        assert_eq!(trail.events(), kernel.trail());
        assert!(update.conflict.is_none());
        assert!(update
            .consequences
            .iter()
            .all(|claim| claim.literal != literal(&checked, ab, false)
                && claim.literal != literal(&checked, bc, false)));
        assert!(update
            .consequences
            .iter()
            .any(|claim| claim.literal == literal(&checked, ac, false)));
    }

    #[test]
    fn shorter_prefix_keeps_live_assignment_for_producer_validation() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let aa = equality(&mut session, a, a);
        session.assert(aa, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        kernel
            .assign_decision(literal(&checked, aa, false))
            .unwrap();
        let shorter = trail.discover();
        assert!(shorter
            .consequences
            .iter()
            .any(|claim| claim.literal == literal(&checked, aa, false)
                && claim.evidence.prefix.events().is_empty()));
        let event = kernel.trail()[0];
        let applied = trail.on_assignment(&kernel, event).unwrap();
        assert!(applied
            .consequences
            .iter()
            .all(|claim| claim.literal != literal(&checked, aa, false)));
    }

    #[test]
    fn identity_order_and_empty_levels_are_enforced() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        session.assert(ab, None).unwrap();
        session.assert(bc, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut other = SatKernel::new(&checked);
        let other_event = {
            other.new_level();
            other.assign_decision(literal(&checked, ab, false)).unwrap();
            other.trail()[0]
        };
        new_level(&mut trail, &mut kernel);
        kernel
            .assign_decision(literal(&checked, ab, false))
            .unwrap();
        let first = kernel.trail()[0];
        assert_eq!(first.occurrence, other_event.occurrence);
        assert_eq!(first.literal, other_event.literal);
        assert_eq!(first.level, other_event.level);
        assert_ne!(first.kernel, other_event.kernel);
        assert!(matches!(
            trail.on_assignment(&kernel, other_event),
            Err(TrailError::WrongKernel)
        ));
        assert!(matches!(
            trail.on_assignment(&other, first),
            Err(TrailError::WrongKernel)
        ));
        assert!(trail.events().is_empty());
        kernel
            .assign_decision(literal(&checked, bc, false))
            .unwrap();
        let second = kernel.trail()[1];
        assert!(matches!(
            trail.on_assignment(&kernel, second),
            Err(TrailError::EventMismatch)
        ));
        trail.on_assignment(&kernel, first).unwrap();
        trail.on_assignment(&kernel, second).unwrap();
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();

        new_level(&mut trail, &mut kernel);
        new_level(&mut trail, &mut kernel);
        assert_eq!(trail.levels(), &[0, 0]);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let removed = kernel.backtrack_to(1).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_eq!(trail.levels(), &[0]);
        assert!(trail.events().is_empty());
        assign(&mut trail, &mut kernel, literal(&checked, bc, false));
        assert_eq!(trail.events()[0].level, 1);

        let unseen = canonical(a, c);
        let mut alien_kernel = SatKernel::new(&checked);
        let mut alien_trail = TheoryTrail::new(Arc::clone(&checked), &alien_kernel).unwrap();
        alien_kernel.new_level();
        assert_eq!(alien_trail.sync_levels(&alien_kernel), Ok(()));
        alien_kernel
            .assign_decision(Literal {
                variable: Variable::Theory(unseen),
                negated: false,
            })
            .unwrap();
        let alien_event = alien_kernel.trail()[0];
        assert!(matches!(
            alien_trail.on_assignment(&alien_kernel, alien_event),
            Err(TrailError::UnencodedAtom(atom)) if atom == unseen
        ));
        assert!(alien_trail.events().is_empty());

        let fresh_capture = self::checked(&mut session);
        assert!(matches!(
            TheoryTrail::new(fresh_capture, &SatKernel::new(&checked)),
            Err(TrailError::WrongCapture)
        ));
    }

    #[test]
    fn nonchronological_backjump_and_retired_query_capture() {
        let mut session = Session::new();
        session.push(1).unwrap();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        session.assert(ab, None).unwrap();
        session.assert(bc, None).unwrap();
        let checked = checked(&mut session);
        session.pop(1).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, bc, false));
        new_level(&mut trail, &mut kernel);
        assert_eq!(trail.closure().equivalent(a, c), Ok(true));
        let backtrack = kernel.backtrack_to(1).unwrap();
        assert_eq!(backtrack.removed.len(), 1);
        trail.on_backtrack(&kernel, &backtrack).unwrap();
        assert_eq!(trail.levels(), &[0]);
        assert_eq!(trail.closure().equivalent(a, b), Ok(true));
        assert_eq!(trail.closure().equivalent(a, c), Ok(false));
        session.reset().unwrap();
        let new_sort = session.declare_sort("U").unwrap();
        let new_a = constant(&mut session, "a", new_sort);
        let new_b = constant(&mut session, "b", new_sort);
        let new_ab = equality(&mut session, new_a, new_b);
        session.assert(new_ab, None).unwrap();
        let new_checked = self::checked(&mut session);
        assert_ne!(new_a, a);
        assert!(matches!(
            TheoryTrail::new(new_checked, &SatKernel::new(&checked)),
            Err(TrailError::WrongCapture)
        ));
        assert_eq!(trail.closure().equivalent(a, b), Ok(true));
    }

    #[test]
    fn root_assignments_survive_level_backtrack() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let ab = equality(&mut session, a, b);
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        session.assert(ab, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        let root = kernel.trail();
        assert!(!root.is_empty());
        for event in &root {
            assert_eq!(event.level, 0);
            trail.on_assignment(&kernel, *event).unwrap();
        }
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        assert_eq!(trail.closure().equivalent(a, b), Ok(true));
        let removed = kernel.backtrack_to(0).unwrap();
        assert_eq!(removed.removed.len(), 1);
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_eq!(trail.events(), root);
        assert_eq!(trail.closure().equivalent(a, b), Ok(false));
    }

    fn supported_terms(snapshot: &QuerySnapshot) -> Vec<Term> {
        let mut terms = HashSet::new();
        let mut pending: Vec<Term> = snapshot
            .assertions()
            .iter()
            .map(|assertion| assertion.term)
            .chain(
                snapshot
                    .assumptions()
                    .iter()
                    .map(|assumption| assumption.term),
            )
            .collect();
        while let Some(term) = pending.pop() {
            if terms.insert(term) {
                pending.extend(snapshot.term(term).unwrap().arguments.iter().copied());
            }
        }
        let mut terms: Vec<Term> = terms.into_iter().collect();
        terms.sort_unstable_by_key(|term| term.identity_key());
        terms
    }

    type BooleanOracleResult = (
        Vec<Term>,
        Vec<Vec<bool>>,
        Option<(ConflictSubject, Option<EventOrigin>, Vec<TruthOrigin>)>,
    );

    fn boolean_oracle(
        checked: &CheckedEncoding,
        events: &[AssignmentEvent],
    ) -> BooleanOracleResult {
        let snapshot = checked.encoding().snapshot();
        let terms = supported_terms(snapshot);
        let positions: HashMap<Term, usize> = terms
            .iter()
            .copied()
            .enumerate()
            .map(|(index, term)| (term, index))
            .collect();
        let mut equal = vec![vec![false; terms.len()]; terms.len()];
        for (index, row) in equal.iter_mut().enumerate() {
            row[index] = true;
        }
        let mut truths = Vec::new();
        let mut negatives = Vec::new();
        for (index, &event) in events.iter().enumerate() {
            let origin = EventOrigin { event, index };
            if let Variable::Theory(TheoryAtom::Equality(left, right)) = event.literal.variable {
                if event.literal.negated {
                    negatives.push((left, right, origin));
                } else {
                    let (left, right) = (positions[&left], positions[&right]);
                    equal[left][right] = true;
                    equal[right][left] = true;
                }
            }
            let mut event_truths = Vec::new();
            for (&term, &literal) in &checked.encoding().term_literals {
                if literal.variable == event.literal.variable {
                    event_truths.push(TruthOrigin {
                        term,
                        value: event.literal.negated == literal.negated,
                        origin,
                    });
                }
            }
            event_truths.sort_unstable_by_key(|truth| truth.term.identity_key());
            truths.extend(event_truths);
        }
        for &left in &truths {
            for &right in &truths {
                if left.value == right.value {
                    let (left, right) = (positions[&left.term], positions[&right.term]);
                    equal[left][right] = true;
                    equal[right][left] = true;
                }
            }
        }
        loop {
            let mut changed = false;
            for left in 0..terms.len() {
                for right in left + 1..terms.len() {
                    if equal[left][right] {
                        continue;
                    }
                    let transitive =
                        (0..terms.len()).any(|middle| equal[left][middle] && equal[middle][right]);
                    let l = snapshot.term(terms[left]).unwrap();
                    let r = snapshot.term(terms[right]).unwrap();
                    let congruent = matches!((l.operator, r.operator),
                        (Operator::Apply(first), Operator::Apply(second)) if first == second)
                        && l.arguments
                            .iter()
                            .zip(&r.arguments)
                            .all(|(a, b)| equal[positions[a]][positions[b]]);
                    if transitive || congruent {
                        equal[left][right] = true;
                        equal[right][left] = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let disequality = negatives
            .iter()
            .find(|&&(left, right, _)| equal[positions[&left]][positions[&right]]);
        let conflict = if let Some(&(left, right, origin)) = disequality {
            Some((
                ConflictSubject::Equality(canonical(left, right)),
                Some(origin),
                Vec::new(),
            ))
        } else {
            truths.iter().enumerate().find_map(|(left, &first)| {
                truths.iter().skip(left + 1).find_map(|&second| {
                    (first.value != second.value
                        && equal[positions[&first.term]][positions[&second.term]])
                        .then_some((
                            ConflictSubject::Boolean(first.term, second.term),
                            None,
                            vec![first, second],
                        ))
                })
            })
        };
        (terms, equal, conflict)
    }

    fn compare_boolean_oracle(
        checked: &CheckedEncoding,
        kernel: &SatKernel,
        trail: &TheoryTrail,
        update: &EqualityUpdate,
    ) {
        let (terms, equal, conflict) = boolean_oracle(checked, trail.events());
        for (left, &first) in terms.iter().enumerate() {
            for (right, &second) in terms.iter().enumerate() {
                if checked.encoding().snapshot().term(first).unwrap().sort
                    == checked.encoding().snapshot().term(second).unwrap().sort
                {
                    assert_eq!(
                        trail.closure().equivalent(first, second),
                        Ok(equal[left][right])
                    );
                }
            }
        }
        assert_eq!(update.conflict.is_some(), conflict.is_some());
        if let Some((subject, disequality, truths)) = conflict {
            let actual = update.conflict.as_ref().unwrap();
            assert_eq!(actual.subject, subject);
            assert_eq!(actual.detected_at.index, trail.events().len() - 1);
            assert_eq!(actual.detected_at.event, *trail.events().last().unwrap());
            assert_eq!(actual.evidence.disequality_origin, disequality);
            assert_eq!(actual.evidence.truth_origins, truths);
            crate::theory_check::check_evidence(
                Arc::clone(&trail.checked),
                kernel,
                &actual.evidence,
            )
            .unwrap();
        } else {
            compare_boolean_discovery_to_truth_scan(checked, kernel, trail, update);
        }
    }

    fn compare_boolean_discovery_to_truth_scan(
        checked: &CheckedEncoding,
        kernel: &SatKernel,
        trail: &TheoryTrail,
        update: &EqualityUpdate,
    ) {
        let mut applications = checked
            .encoding()
            .theory_atoms()
            .iter()
            .filter_map(|atom| match atom {
                TheoryAtom::BooleanApplication(term) => Some(*term),
                TheoryAtom::Equality(_, _) => None,
            })
            .collect::<Vec<_>>();
        applications.sort_unstable_by_key(|term| term.identity_key());
        let actual = update
            .consequences
            .iter()
            .filter(|consequence| {
                matches!(
                    consequence.literal.variable,
                    Variable::Theory(TheoryAtom::BooleanApplication(_))
                )
            })
            .collect::<Vec<_>>();
        let mut expected = Vec::new();
        for term in applications {
            let source = trail
                .state
                .truths
                .iter()
                .copied()
                .find(|truth| trail.closure().equivalent(term, truth.term).unwrap());
            if let Some(source) = source {
                let literal = Literal {
                    variable: Variable::Theory(TheoryAtom::BooleanApplication(term)),
                    negated: !source.value,
                };
                if !trail.events().iter().any(|event| event.literal == literal) {
                    expected.push((literal, source));
                }
            }
        }
        assert_eq!(actual.len(), expected.len());
        for (consequence, (literal, source)) in actual.into_iter().zip(expected) {
            assert_eq!(consequence.literal, literal);
            assert_eq!(
                consequence.evidence.truth_origins,
                vec![trail.truth_origin(source)]
            );
            assert_eq!(consequence.evidence.prefix.events(), trail.events());
            assert_eq!(consequence.evidence.disequality_origin, None);
            let Variable::Theory(TheoryAtom::BooleanApplication(term)) = literal.variable else {
                unreachable!()
            };
            assert_eq!(
                consequence.evidence.paths,
                vec![trail
                    .closure()
                    .witness_path(term, source.term)
                    .unwrap()
                    .unwrap()]
            );
            let checked_evidence = crate::theory_check::check_evidence(
                Arc::clone(&trail.checked),
                kernel,
                &consequence.evidence,
            )
            .unwrap();
            assert_eq!(
                checked_evidence.truths(),
                &consequence.evidence.truth_origins
            );
            assert!(checked_evidence.matches_source(&consequence.evidence));
        }
    }

    #[test]
    fn assigned_boolean_values_close_nested_uf_and_preserve_frozen_causes() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let q = session.declare("q", &[u], boolean).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let r = session.declare("r", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let qb = session.apply(q, &[b]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsehood = session.bool_const(false).unwrap();
        let conjunction = session.construct(Operator::And, &[pa, qb]).unwrap();
        let ftrue = session.apply(f, &[truth]).unwrap();
        let ffalse = session.apply(f, &[falsehood]).unwrap();
        let fpa = session.apply(f, &[pa]).unwrap();
        let fand = session.apply(f, &[conjunction]).unwrap();
        let eq_true_pa = equality(&mut session, ftrue, fpa);
        let eq_true_and = equality(&mut session, ftrue, fand);
        let eq_true_false = equality(&mut session, ftrue, ffalse);
        let rftrue = session.apply(r, &[ftrue]).unwrap();
        let rfpa = session.apply(r, &[fpa]).unwrap();
        let bool_result_eq = equality(&mut session, rftrue, rfpa);
        for term in [eq_true_pa, eq_true_and, eq_true_false, bool_result_eq, pb] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let steps = [
            (truth, false),
            (falsehood, true),
            (pa, false),
            (qb, false),
            (conjunction, false),
            (rftrue, false),
        ];
        for (term, negated) in steps {
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, term, negated));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none());
        }
        assert_eq!(trail.closure().equivalent(ftrue, fpa), Ok(true));
        assert_eq!(trail.closure().equivalent(ftrue, fand), Ok(true));
        assert_eq!(trail.closure().equivalent(rftrue, rfpa), Ok(true));
        assert_eq!(trail.closure().equivalent(ftrue, ffalse), Ok(false));
        let update = trail.discover();
        assert!(update
            .consequences
            .iter()
            .any(|candidate| candidate.literal == literal(&checked, eq_true_pa, false)));
        assert!(update
            .consequences
            .iter()
            .any(|candidate| candidate.literal == literal(&checked, rfpa, false)));
        assert!(!update
            .consequences
            .iter()
            .any(|candidate| candidate.literal == literal(&checked, eq_true_false, true)));
        let evidence = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, eq_true_pa, false))
            .unwrap()
            .evidence
            .clone();
        let bool_causes: Vec<_> = evidence
            .witnesses
            .iter()
            .filter_map(|owned| owned.boolean_origins)
            .collect();
        assert!(!bool_causes.is_empty());
        for (left, right) in bool_causes {
            assert!(evidence.prefix.contains_origin(left.origin));
            assert!(evidence.prefix.contains_origin(right.origin));
            assert_eq!(left.value, right.value);
        }
        let backtrack = kernel.backtrack_to(0).unwrap();
        let update = trail.on_backtrack(&kernel, &backtrack).unwrap();
        compare_boolean_oracle(&checked, &kernel, &trail, &update);
        assert_eq!(trail.closure().equivalent(ftrue, fpa), Ok(false));
        assert_eq!(evidence.prefix.events().len(), steps.len());
    }

    #[test]
    fn aliased_equality_terms_reflect_one_occurrence_and_flip_after_backtrack() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let f = session.declare("f", &[boolean], u).unwrap();
        let ab = equality(&mut session, a, b);
        let ba = equality(&mut session, b, a);
        let fab = session.apply(f, &[ab]).unwrap();
        let fba = session.apply(f, &[ba]).unwrap();
        let target = equality(&mut session, fab, fba);
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        assert_eq!(
            checked.encoding().term_literal(ab),
            checked.encoding().term_literal(ba)
        );
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        for negated in [false, true] {
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, ab, negated));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none());
            assert_eq!(trail.closure().equivalent(ab, ba), Ok(true));
            assert_eq!(trail.closure().equivalent(fab, fba), Ok(true));
            let candidate = update
                .consequences
                .iter()
                .find(|candidate| candidate.literal == literal(&checked, target, false))
                .unwrap();
            let sources = candidate
                .evidence
                .witnesses
                .iter()
                .find_map(|witness| witness.boolean_origins)
                .unwrap();
            assert_eq!(sources.0.origin.index, 0);
            assert_eq!(sources.1.origin.index, 0);
            assert_eq!(sources.0.value, !negated);
            assert_eq!(sources.1.value, !negated);
            let backtrack = kernel.backtrack_to(0).unwrap();
            let update = trail.on_backtrack(&kernel, &backtrack).unwrap();
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert_eq!(trail.closure().equivalent(ab, ba), Ok(false));
        }
    }

    #[test]
    fn opposite_boolean_truth_conflicts_after_uf_merge() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        session.assert(pa, None).unwrap();
        session.assert(pb, None).unwrap();
        session.assert(ab, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        let first = assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        compare_boolean_oracle(&checked, &kernel, &trail, &first);
        new_level(&mut trail, &mut kernel);
        let second = assign(&mut trail, &mut kernel, literal(&checked, pb, true));
        compare_boolean_oracle(&checked, &kernel, &trail, &second);
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        compare_boolean_oracle(&checked, &kernel, &trail, &update);
        let conflict = update.conflict.unwrap();
        assert!(matches!(conflict.subject, ConflictSubject::Boolean(_, _)));
        assert_eq!(conflict.detected_at.index, 2);
        assert_eq!(conflict.evidence.truth_origins.len(), 2);
        for source in &conflict.evidence.truth_origins {
            assert!(conflict.evidence.prefix.contains_origin(source.origin));
            assert!(source.origin.index < conflict.evidence.prefix.events().len());
        }
        assert!(conflict
            .evidence
            .witnesses
            .iter()
            .any(|owned| matches!(owned.witness.kind, WitnessKind::Congruence { .. })));
        assert!(matches!(
            trail.on_assignment(&kernel, conflict.detected_at.event),
            Err(TrailError::ConflictPending)
        ));
        let backtrack = kernel.backtrack_to(1).unwrap();
        let update = trail.on_backtrack(&kernel, &backtrack).unwrap();
        compare_boolean_oracle(&checked, &kernel, &trail, &update);
        assert!(update.conflict.is_none());
        assert_eq!(trail.closure().equivalent(pa, pb), Ok(false));
        assert_eq!(conflict.evidence.prefix.events().len(), 3);
    }

    #[test]
    fn opposite_truth_conflict_keeps_earliest_pair_through_later_merge() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let qb = session.apply(p, &[b]).unwrap();
        let rc = session.apply(p, &[c]).unwrap();
        let bc = equality(&mut session, b, c);
        for term in [pa, qb, rc, bc] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        for order in [[pa, qb, rc], [qb, pa, rc]] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            for term in order {
                new_level(&mut trail, &mut kernel);
                let update = assign(&mut trail, &mut kernel, literal(&checked, term, term == qb));
                compare_boolean_oracle(&checked, &kernel, &trail, &update);
                assert!(update.conflict.is_none());
            }
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, bc, false));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            let conflict = update.conflict.unwrap();
            assert_eq!(
                conflict.subject,
                ConflictSubject::Boolean(order[0], order[1])
            );
            assert_eq!(
                conflict
                    .evidence
                    .truth_origins
                    .iter()
                    .map(|truth| truth.origin.index)
                    .collect::<Vec<_>>(),
                vec![0, 1]
            );
            assert!(conflict
                .evidence
                .witnesses
                .iter()
                .any(|owned| owned.boolean_origins.is_some()));
        }
    }

    #[test]
    fn same_event_aliases_keep_first_truth_index() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let d = constant(&mut session, "d", u);
        let cd = equality(&mut session, c, d);
        let dc = equality(&mut session, d, c);
        let ab = equality(&mut session, a, b);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        for term in [cd, dc, pa, pb, ab] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        assert_eq!(literal(&checked, cd, false), literal(&checked, dc, false));
        for alias_value in [true, false] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            for (term, value) in [(cd, alias_value), (pa, alias_value), (pb, !alias_value)] {
                new_level(&mut trail, &mut kernel);
                let update = assign(&mut trail, &mut kernel, literal(&checked, term, !value));
                compare_boolean_oracle(&checked, &kernel, &trail, &update);
                assert!(update.conflict.is_none());
            }
            let same_event = trail
                .state
                .truths
                .iter()
                .filter(|truth| truth.event_index == 0 && truth.value == alias_value)
                .count();
            assert!(same_event >= 2);
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            let conflict = update.conflict.unwrap();
            assert_eq!(conflict.evidence.truth_origins[0].origin.index, 0);
            assert_eq!(conflict.evidence.truth_origins[1].origin.index, 2);
            assert_eq!(conflict.evidence.truth_origins[0].term, cd);
        }
    }

    #[test]
    fn opposite_truth_conflict_after_more_than_1024_truths() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let mut positives = Vec::new();
        let mut first_argument = None;
        for index in 0..1025 {
            let argument = constant(&mut session, &format!("a{index}"), u);
            first_argument.get_or_insert(argument);
            let term = session.apply(p, &[argument]).unwrap();
            session.assert(term, None).unwrap();
            positives.push(term);
        }
        let negative_argument = constant(&mut session, "negative_argument", u);
        let negative = session.apply(p, &[negative_argument]).unwrap();
        let link = equality(&mut session, first_argument.unwrap(), negative_argument);
        session.assert(negative, None).unwrap();
        session.assert(link, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        for &term in &positives {
            kernel.new_level();
            kernel
                .assign_decision(literal(&checked, term, false))
                .unwrap();
            trail
                .state
                .apply_impl(*kernel.trail().last().unwrap(), None)
                .unwrap();
            assert!(trail.state.conflict.is_none());
        }
        assert!(trail.state.truths.len() > 1024);
        let old_scan_source = trail
            .state
            .truths
            .iter()
            .find(|truth| {
                trail
                    .closure()
                    .equivalent(positives[1024], truth.term)
                    .unwrap()
            })
            .unwrap();
        assert_eq!(old_scan_source.term, positives[0]);
        assert!(trail.discover().conflict.is_none());
        kernel.new_level();
        kernel
            .assign_decision(literal(&checked, negative, true))
            .unwrap();
        trail
            .state
            .apply_impl(*kernel.trail().last().unwrap(), None)
            .unwrap();
        assert!(trail.state.conflict.is_none());
        kernel.new_level();
        kernel
            .assign_decision(literal(&checked, link, false))
            .unwrap();
        trail
            .state
            .apply_impl(*kernel.trail().last().unwrap(), None)
            .unwrap();
        let conflict = trail.discover().conflict.unwrap();
        assert_eq!(
            conflict.subject,
            ConflictSubject::Boolean(positives[0], negative)
        );
        assert_eq!(conflict.detected_at.index, 1026);
        assert_eq!(conflict.evidence.truth_origins[0].origin.index, 0);
        assert_eq!(conflict.evidence.truth_origins[1].origin.index, 1025);
        crate::theory_check::check_evidence(Arc::clone(&checked), &kernel, &conflict.evidence)
            .unwrap();
    }

    #[test]
    fn stopped_boolean_update_poisoned_and_replay_recovers_conflict() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        for term in [pa, pb, ab] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut stopped = false;
        for limit in 1..100 {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            new_level(&mut trail, &mut kernel);
            assign(&mut trail, &mut kernel, literal(&checked, pa, false));
            new_level(&mut trail, &mut kernel);
            kernel.assign_decision(literal(&checked, pb, true)).unwrap();
            let event = *kernel.trail().last().unwrap();
            let control = stopping_control(limit, Rc::new(Cell::new(0)));
            let result = trail.on_assignment_controlled(&kernel, event, &control);
            if matches!(result, Err(ProducerFailure::Stopped(StopReason::TimedOut)))
                && trail.state.events.len() == 2
                && trail.state.first_truth == [Some(1), Some(0)]
            {
                assert_eq!(trail.stopped, Some(StopReason::TimedOut));
                assert!(matches!(
                    trail.on_assignment_controlled(
                        &kernel,
                        event,
                        &CheckControl::new(&CheckLimits::default())
                    ),
                    Err(ProducerFailure::Stopped(StopReason::TimedOut))
                ));
                stopped = true;
                break;
            }
        }
        assert!(
            stopped,
            "no stop observed after both truth anchors entered state"
        );

        let mut kernel = SatKernel::new(&checked);
        let mut fresh = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut fresh, &mut kernel);
        assign(&mut fresh, &mut kernel, literal(&checked, pa, false));
        new_level(&mut fresh, &mut kernel);
        assign(&mut fresh, &mut kernel, literal(&checked, pb, true));
        new_level(&mut fresh, &mut kernel);
        let update = assign(&mut fresh, &mut kernel, literal(&checked, ab, false));
        compare_boolean_oracle(&checked, &kernel, &fresh, &update);
        assert!(update.conflict.is_some());
    }

    #[test]
    fn disequality_precedes_simultaneous_opposite_truth_conflict() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let fafb = equality(&mut session, fa, fb);
        for term in [pa, pb, ab, fafb] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        for (term, negated) in [(pa, false), (pb, true), (fafb, true)] {
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, term, negated));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none());
        }
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        compare_boolean_oracle(&checked, &kernel, &trail, &update);
        let conflict = update.conflict.unwrap();
        assert_eq!(
            conflict.subject,
            ConflictSubject::Equality(canonical(fa, fb))
        );
        assert_eq!(conflict.evidence.disequality_origin.unwrap().index, 2);
        assert!(conflict.evidence.truth_origins.is_empty());
    }

    #[test]
    fn backtrack_rebuild_keeps_each_surviving_truth_polarity() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let pc = session.apply(p, &[c]).unwrap();
        let ab = equality(&mut session, a, b);
        let ac = equality(&mut session, a, c);
        for term in [pa, pb, pc, ab, ac] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        for surviving_value in [true, false] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            new_level(&mut trail, &mut kernel);
            assign(
                &mut trail,
                &mut kernel,
                literal(&checked, pa, !surviving_value),
            );
            new_level(&mut trail, &mut kernel);
            assign(
                &mut trail,
                &mut kernel,
                literal(&checked, pb, surviving_value),
            );
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_some());

            let removed = kernel.backtrack_to(1).unwrap();
            let update = trail.on_backtrack(&kernel, &removed).unwrap();
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none());
            new_level(&mut trail, &mut kernel);
            assign(
                &mut trail,
                &mut kernel,
                literal(&checked, pc, surviving_value),
            );
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, ac, false));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            let conflict = update.conflict.unwrap();
            assert_eq!(conflict.subject, ConflictSubject::Boolean(pa, pc));
            assert_eq!(conflict.evidence.truth_origins[0].value, surviving_value);
        }
    }

    #[test]
    fn boolean_uf_sat_model_and_unsat_agree_with_truth_conflict() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        let ab = equality(&mut session, a, b);
        session.assert(pa, None).unwrap();
        session.assert(not_pb, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(crate::session::CheckStatus::Sat)
        );
        let model = session.current_model().unwrap();
        assert_eq!(model.value(pa), Some(model.boolean(true)));
        assert_eq!(model.value(pb), Some(model.boolean(false)));
        session.assert(ab, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(crate::session::CheckStatus::Unsat)
        );
        assert!(session.current_model().is_none());
    }

    #[test]
    fn boolean_result_congruence_propagates_both_truth_values() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        session.assert(pa, None).unwrap();
        session.assert(pb, None).unwrap();
        session.assert(ab, None).unwrap();
        let checked = checked(&mut session);
        for negated in [false, true] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            new_level(&mut trail, &mut kernel);
            assign(&mut trail, &mut kernel, literal(&checked, ab, false));
            new_level(&mut trail, &mut kernel);
            let update = assign(&mut trail, &mut kernel, literal(&checked, pa, negated));
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(!update
                .consequences
                .iter()
                .any(|candidate| candidate.literal == literal(&checked, pa, negated)));
            let candidate = update
                .consequences
                .iter()
                .find(|candidate| candidate.literal == literal(&checked, pb, negated))
                .unwrap();
            assert_eq!(candidate.evidence.truth_origins.len(), 1);
            let source = candidate.evidence.truth_origins[0];
            assert!(source.term == pa || source.term == ab);
            assert_eq!(source.value, !negated);
            assert!(candidate.evidence.prefix.contains_origin(source.origin));
            assert!(candidate
                .evidence
                .witnesses
                .iter()
                .any(|witness| matches!(witness.witness.kind, WitnessKind::Congruence { .. })));
        }
    }

    #[test]
    fn boolean_discovery_matches_truth_scan_after_late_merges_and_backtrack() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let arguments = (0..5)
            .map(|index| constant(&mut session, &format!("a{index}"), u))
            .collect::<Vec<_>>();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let applications = arguments
            .iter()
            .map(|&argument| session.apply(p, &[argument]).unwrap())
            .collect::<Vec<_>>();
        let links = [
            equality(&mut session, arguments[0], arguments[2]),
            equality(&mut session, arguments[1], arguments[3]),
        ];
        for &term in applications.iter().chain(&links) {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        for order in [[(0, true), (1, false)], [(1, false), (0, true)]] {
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            for (index, value) in order {
                new_level(&mut trail, &mut kernel);
                let update = assign(
                    &mut trail,
                    &mut kernel,
                    literal(&checked, applications[index], !value),
                );
                compare_boolean_oracle(&checked, &kernel, &trail, &update);
                assert!(update.conflict.is_none());
            }
            let unmatched = trail.discover();
            compare_boolean_oracle(&checked, &kernel, &trail, &unmatched);
            assert!(unmatched.consequences.iter().all(|candidate| {
                !matches!(
                    candidate.literal.variable,
                    Variable::Theory(TheoryAtom::BooleanApplication(term))
                        if applications[2..].contains(&term)
                )
            }));
            for &link in &links {
                new_level(&mut trail, &mut kernel);
                let update = assign(&mut trail, &mut kernel, literal(&checked, link, false));
                compare_boolean_oracle(&checked, &kernel, &trail, &update);
                assert!(update.conflict.is_none());
            }
            let discovered = trail.discover();
            let sources = discovered
                .consequences
                .iter()
                .filter_map(|candidate| match candidate.literal.variable {
                    Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
                        Some((term, candidate.evidence.truth_origins[0].term))
                    }
                    _ => None,
                })
                .collect::<HashMap<_, _>>();
            assert_eq!(sources[&applications[2]], applications[0]);
            assert_eq!(sources[&applications[3]], applications[1]);
            assert!(!sources.contains_key(&applications[4]));
            let removed = kernel.backtrack_to(2).unwrap();
            let update = trail.on_backtrack(&kernel, &removed).unwrap();
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none());
        }
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn boolean_discovery_consequence_authenticates_with_proofs() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        for term in [pa, pb, ab] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let proofs = ProofStore::new(&checked).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        new_level(&mut trail, &mut kernel);
        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        new_level(&mut trail, &mut kernel);
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        compare_boolean_discovery_to_truth_scan(&checked, &kernel, &trail, &update);
        let consequence = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, pb, false))
            .unwrap();
        let token = crate::theory_check::check_evidence_with_proofs(
            Arc::clone(&checked),
            &kernel,
            &consequence.evidence,
            &proofs,
        )
        .unwrap();
        assert_eq!(token.truths(), &[trail.truth_origin(trail.state.truths[0])]);
        assert_eq!(
            token
                .premises()
                .iter()
                .map(|premise| premise.origin().index)
                .collect::<Vec<_>>(),
            vec![0, 1]
        );
        let clause = crate::theory_clause::derive_consequence(token, consequence).unwrap();
        clause.check_certificate().unwrap();
    }

    #[test]
    fn generated_boolean_uf_prefixes_match_two_valued_oracle() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let q = session.declare("q", &[u], boolean).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let r = session.declare("r", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let qa = session.apply(q, &[a]).unwrap();
        let qb = session.apply(q, &[b]).unwrap();
        let conjunction = session.construct(Operator::And, &[pa, qb]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsehood = session.bool_const(false).unwrap();
        let ab = equality(&mut session, a, b);
        let ba = equality(&mut session, b, a);
        let arguments = [pa, pb, qa, qb, conjunction, truth, falsehood, ab, ba];
        let outputs: Vec<Term> = arguments
            .iter()
            .map(|&argument| session.apply(f, &[argument]).unwrap())
            .collect();
        for &output in &outputs {
            let result = session.apply(r, &[output]).unwrap();
            session.assert(result, None).unwrap();
        }
        let target = equality(&mut session, outputs[7], outputs[8]);
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        for seed in 1u64..=24 {
            let mut bits = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let pa_value = bits & 1 != 0;
            let qb_value = bits & 8 != 0;
            let values = [
                true,
                false,
                pa_value,
                bits & 2 != 0,
                bits & 4 != 0,
                qb_value,
                pa_value && qb_value,
                bits & 16 != 0,
            ];
            let assigned = [truth, falsehood, pa, pb, qa, qb, conjunction, ab];
            let mut order = [0usize, 1, 2, 3, 4, 5, 6, 7];
            for index in (1..order.len()).rev() {
                bits = bits.wrapping_mul(6364136223846793005).wrapping_add(1);
                order.swap(index, (bits as usize) % (index + 1));
            }
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            compare_boolean_oracle(&checked, &kernel, &trail, &trail.discover());
            for choice in order {
                new_level(&mut trail, &mut kernel);
                let update = assign(
                    &mut trail,
                    &mut kernel,
                    literal(&checked, assigned[choice], !values[choice]),
                );
                compare_boolean_oracle(&checked, &kernel, &trail, &update);
                if update.conflict.is_some() {
                    break;
                }
            }
            let backtrack = kernel.backtrack_to(0).unwrap();
            let update = trail.on_backtrack(&kernel, &backtrack).unwrap();
            compare_boolean_oracle(&checked, &kernel, &trail, &update);
            assert!(update.conflict.is_none(), "seed {seed}");
        }
    }

    fn matrix(
        snapshot: &QuerySnapshot,
        terms: &[Term],
        events: &[AssignmentEvent],
    ) -> Vec<Vec<bool>> {
        let mut index = HashMap::new();
        for (position, &term) in terms.iter().enumerate() {
            index.insert(term, position);
        }
        let count = terms.len();
        let mut eq = vec![vec![false; count]; count];
        for (position, row) in eq.iter_mut().enumerate() {
            row[position] = true;
        }
        for event in events {
            if let Variable::Theory(TheoryAtom::Equality(left, right)) = event.literal.variable {
                if !event.literal.negated {
                    let left = index[&left];
                    let right = index[&right];
                    eq[left][right] = true;
                    eq[right][left] = true;
                }
            }
        }
        loop {
            let mut changed = false;
            for left in 0..count {
                for right in 0..count {
                    if eq[left][right] {
                        continue;
                    }
                    let transitive = (0..count).any(|middle| eq[left][middle] && eq[middle][right]);
                    let l = snapshot.term(terms[left]).unwrap();
                    let r = snapshot.term(terms[right]).unwrap();
                    let congruent = matches!((l.operator, r.operator),
                        (Operator::Apply(first), Operator::Apply(second)) if first == second)
                        && l.arguments
                            .iter()
                            .zip(&r.arguments)
                            .all(|(a, b)| eq[index[a]][index[b]]);
                    if transitive || congruent {
                        eq[left][right] = true;
                        eq[right][left] = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                return eq;
            }
        }
    }

    fn compare_oracle(
        checked: &CheckedEncoding,
        trail: &TheoryTrail,
        terms: &[Term],
        update: &EqualityUpdate,
    ) {
        let snapshot = checked.encoding().snapshot();
        let oracle = matrix(snapshot, terms, trail.events());
        let index: HashMap<_, _> = terms
            .iter()
            .copied()
            .enumerate()
            .map(|(i, term)| (term, i))
            .collect();
        for (i, &left) in terms.iter().enumerate() {
            for (j, &right) in terms.iter().enumerate() {
                assert_eq!(trail.closure().equivalent(left, right), Ok(oracle[i][j]));
            }
        }
        let negative: Vec<(Term, Term)> = trail
            .events()
            .iter()
            .filter_map(|event| match event.literal.variable {
                Variable::Theory(TheoryAtom::Equality(left, right)) if event.literal.negated => {
                    Some((left, right))
                }
                _ => None,
            })
            .collect();
        let conflict = negative
            .iter()
            .any(|&(left, right)| oracle[index[&left]][index[&right]]);
        assert_eq!(update.conflict.is_some(), conflict);
        if conflict {
            return;
        }
        for &atom in checked.encoding().theory_atoms() {
            let TheoryAtom::Equality(left, right) = atom else {
                continue;
            };
            let positive = oracle[index[&left]][index[&right]];
            let negative_implied = negative.iter().any(|&(a, b)| {
                (oracle[index[&left]][index[&a]] && oracle[index[&right]][index[&b]])
                    || (oracle[index[&left]][index[&b]] && oracle[index[&right]][index[&a]])
            });
            let found = update
                .consequences
                .iter()
                .find(|candidate| candidate.literal.variable == Variable::Theory(atom));
            let expected = if positive {
                Some(true)
            } else if negative_implied {
                Some(false)
            } else {
                None
            }
            .filter(|&value| {
                !trail.events().iter().any(|event| {
                    event.literal
                        == Literal {
                            variable: Variable::Theory(atom),
                            negated: !value,
                        }
                })
            });
            assert_eq!(found.map(|candidate| !candidate.literal.negated), expected);
        }
    }

    #[test]
    fn generated_nested_prefixes_match_pairwise_oracle() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let c = constant(&mut session, "c", sort);
        let f: Declaration = session.declare("f", &[sort], sort).unwrap();
        let g: Declaration = session.declare("g", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let fc = session.apply(f, &[c]).unwrap();
        let gfa = session.apply(g, &[fa]).unwrap();
        let gfb = session.apply(g, &[fb]).unwrap();
        let gfc = session.apply(g, &[fc]).unwrap();
        let terms = [a, b, c, fa, fb, fc, gfa, gfb, gfc];
        let pairs = [
            (a, b),
            (b, c),
            (a, c),
            (fa, fb),
            (fb, fc),
            (gfa, gfc),
            (gfa, gfb),
        ];
        let equality_terms: Vec<Term> = pairs
            .iter()
            .map(|&(left, right)| equality(&mut session, left, right))
            .collect();
        for &term in &equality_terms {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let choices = [0usize, 1, 2, 3, 4, 5];
        for first in choices {
            for second in choices {
                if first == second {
                    continue;
                }
                let mut kernel = SatKernel::new(&checked);
                let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
                compare_oracle(&checked, &trail, &terms, &trail.discover());
                new_level(&mut trail, &mut kernel);
                let first_literal = literal(&checked, equality_terms[first], first % 2 == 1);
                let update = assign(&mut trail, &mut kernel, first_literal);
                compare_oracle(&checked, &trail, &terms, &update);
                if update.conflict.is_none() {
                    new_level(&mut trail, &mut kernel);
                    let second_literal = literal(&checked, equality_terms[second], second % 2 == 0);
                    let update = assign(&mut trail, &mut kernel, second_literal);
                    compare_oracle(&checked, &trail, &terms, &update);
                }
                let backtrack = kernel.backtrack_to(0).unwrap();
                let update = trail.on_backtrack(&kernel, &backtrack).unwrap();
                compare_oracle(&checked, &trail, &terms, &update);
            }
        }
    }
}
