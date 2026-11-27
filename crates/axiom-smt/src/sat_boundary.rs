use std::collections::{HashMap, HashSet, VecDeque};

use crate::encoding::{Encoding, Literal, Variable};
use crate::encoding_check::{check, CheckedEncoding};
use crate::query::{CancellationToken, CheckLimits};
#[cfg(feature = "proofs")]
use crate::sat::SatClauseId;
use crate::sat::{AssignmentError, OccurrenceId, Propagation, ReasonError, SatKernel};
use crate::session::Session;
use crate::term::{Operator, Term};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    Ready,
    Solving,
    Callback,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoundaryError {
    WrongPhase,
    InvalidLiteral,
    Unobserved,
    Assigned,
    StaleReason,
    MissingReason,
    NoExternalClause,
    IncompleteReason,
    UnexplainedCandidate,
    OutOfOrderNotification,
    Assignment(AssignmentError),
    Reason(ReasonError),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Event {
    AssignmentBatch(Vec<i32>),
    NewLevel(usize),
    Backtrack(usize, Vec<OccurrenceId>),
    Observed(i32),
    Unobserved(i32),
    CandidateRejected(Vec<i32>),
    FreshAtom(i32),
    ExternalClause(Vec<i32>),
    StaticClause(Vec<i32>),
}

struct ReasonStream {
    literal: i32,
    occurrence: OccurrenceId,
    remaining: VecDeque<i32>,
}

struct BoundaryTranscript {
    kernel: SatKernel,
    variables: Vec<Variable>,
    numbers: HashMap<Variable, i32>,
    observed: HashSet<i32>,
    reported: HashSet<OccurrenceId>,
    phase: Phase,
    assumptions: Vec<i32>,
    active_assumptions: Vec<i32>,
    pending_reasons: HashMap<i32, OccurrenceId>,
    reason_stream: Option<ReasonStream>,
    external_clauses: VecDeque<(bool, VecDeque<i32>)>,
    explanation_pending: bool,
    reject_next_model: bool,
    terminator: Option<CancellationToken>,
    events: Vec<Event>,
    #[cfg(feature = "proofs")]
    proof: ProofTranscript,
}

impl BoundaryTranscript {
    fn new(checked: &CheckedEncoding) -> Self {
        Self {
            kernel: SatKernel::new(checked),
            variables: Vec::new(),
            numbers: HashMap::new(),
            observed: HashSet::new(),
            reported: HashSet::new(),
            phase: Phase::Ready,
            assumptions: Vec::new(),
            active_assumptions: Vec::new(),
            pending_reasons: HashMap::new(),
            reason_stream: None,
            external_clauses: VecDeque::new(),
            explanation_pending: false,
            reject_next_model: false,
            terminator: None,
            events: Vec::new(),
            #[cfg(feature = "proofs")]
            proof: ProofTranscript::default(),
        }
    }

    fn number(&mut self, variable: Variable) -> i32 {
        if let Some(&number) = self.numbers.get(&variable) {
            return number;
        }
        let number = i32::try_from(self.variables.len() + 1).unwrap();
        self.variables.push(variable);
        self.numbers.insert(variable, number);
        number
    }

    fn encode(&self, literal: Literal) -> Result<i32, BoundaryError> {
        let number = *self
            .numbers
            .get(&literal.variable)
            .ok_or(BoundaryError::InvalidLiteral)?;
        Ok(if literal.negated { -number } else { number })
    }

    fn decode(&self, number: i32) -> Result<Literal, BoundaryError> {
        if number == 0 || number == i32::MIN {
            return Err(BoundaryError::InvalidLiteral);
        }
        let index = usize::try_from(number.unsigned_abs() - 1).unwrap();
        let variable = *self
            .variables
            .get(index)
            .ok_or(BoundaryError::InvalidLiteral)?;
        Ok(Literal {
            variable,
            negated: number < 0,
        })
    }

    fn add_observed_var(&mut self, number: i32) -> Result<(), BoundaryError> {
        if number <= 0 {
            return Err(BoundaryError::InvalidLiteral);
        }
        self.decode(number)?;
        let fresh_observation = self.observed.insert(number);
        self.events.push(Event::Observed(number));
        if fresh_observation && self.explanation_pending && self.phase == Phase::Callback {
            self.explanation_pending = false;
            self.events.push(Event::FreshAtom(number));
        }
        Ok(())
    }

    fn remove_observed_var(&mut self, number: i32) -> Result<(), BoundaryError> {
        if !self.observed.contains(&number) {
            return Err(BoundaryError::Unobserved);
        }
        let positive = self.decode(number)?;
        if self.kernel.current_occurrence(positive).is_some()
            || self.kernel.current_occurrence(opposite(positive)).is_some()
        {
            return Err(BoundaryError::Assigned);
        }
        self.observed.remove(&number);
        self.events.push(Event::Unobserved(number));
        Ok(())
    }

    fn connect_terminator(&mut self, token: CancellationToken) -> Result<(), BoundaryError> {
        if self.phase != Phase::Ready {
            return Err(BoundaryError::WrongPhase);
        }
        self.terminator = Some(token);
        Ok(())
    }

    fn terminate(&self) -> bool {
        self.terminator
            .as_ref()
            .is_some_and(CancellationToken::is_cancelled)
    }

    fn assume(&mut self, number: i32) -> Result<(), BoundaryError> {
        if self.phase != Phase::Ready {
            return Err(BoundaryError::WrongPhase);
        }
        self.decode(number)?;
        self.assumptions.push(number);
        Ok(())
    }

    fn start_solve(&mut self) -> Result<(), BoundaryError> {
        if self.phase != Phase::Ready {
            return Err(BoundaryError::WrongPhase);
        }
        self.active_assumptions = std::mem::take(&mut self.assumptions);
        self.phase = Phase::Solving;
        Ok(())
    }

    fn enter_callback(&mut self) -> Result<(), BoundaryError> {
        if self.phase != Phase::Solving {
            return Err(BoundaryError::WrongPhase);
        }
        self.phase = Phase::Callback;
        Ok(())
    }

    fn leave_callback(&mut self) -> Result<(), BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        if self.reason_stream.is_some() {
            return Err(BoundaryError::IncompleteReason);
        }
        if self.explanation_pending {
            return Err(BoundaryError::UnexplainedCandidate);
        }
        self.phase = Phase::Solving;
        Ok(())
    }

    fn finish_solve(&mut self) -> Result<(), BoundaryError> {
        if self.phase != Phase::Solving || self.explanation_pending {
            return Err(BoundaryError::UnexplainedCandidate);
        }
        self.phase = Phase::Ready;
        self.active_assumptions.clear();
        Ok(())
    }

    fn notify_new_decision_level(&mut self) -> Result<usize, BoundaryError> {
        if self.phase != Phase::Solving {
            return Err(BoundaryError::WrongPhase);
        }
        let level = self.kernel.new_level();
        self.events.push(Event::NewLevel(level));
        Ok(level)
    }

    fn decide(&mut self, number: i32) -> Result<OccurrenceId, BoundaryError> {
        if self.phase != Phase::Solving {
            return Err(BoundaryError::WrongPhase);
        }
        let literal = self.decode(number)?;
        self.kernel
            .assign_decision(literal)
            .map_err(BoundaryError::Assignment)
    }

    fn notify_assignment(&mut self, batch: &[i32]) -> Result<(), BoundaryError> {
        if self.phase != Phase::Solving {
            return Err(BoundaryError::WrongPhase);
        }
        let expected: Vec<_> = self
            .kernel
            .trail()
            .into_iter()
            .filter(|event| {
                self.numbers
                    .get(&event.literal.variable)
                    .is_some_and(|number| self.observed.contains(number))
                    && !self.reported.contains(&event.occurrence)
            })
            .collect();
        if batch.len() > expected.len() {
            return Err(BoundaryError::OutOfOrderNotification);
        }
        for (&number, event) in batch.iter().zip(&expected) {
            if self.encode(event.literal)? != number {
                return Err(BoundaryError::OutOfOrderNotification);
            }
        }
        for event in expected.iter().take(batch.len()) {
            self.reported.insert(event.occurrence);
        }
        self.events.push(Event::AssignmentBatch(batch.to_vec()));
        Ok(())
    }

    fn notify_backtrack(&mut self, new_level: usize) -> Result<(), BoundaryError> {
        if self.phase != Phase::Solving {
            return Err(BoundaryError::WrongPhase);
        }
        let event = self
            .kernel
            .backtrack_to(new_level)
            .map_err(|_| BoundaryError::WrongPhase)?;
        let removed: Vec<_> = event.removed.iter().map(|entry| entry.occurrence).collect();
        for occurrence in &removed {
            self.reported.remove(occurrence);
        }
        self.events.push(Event::Backtrack(new_level, removed));
        Ok(())
    }

    fn record_propagation(&mut self, number: i32) -> Result<(), BoundaryError> {
        let literal = self.decode(number)?;
        if !self.observed.contains(&number.abs()) {
            return Err(BoundaryError::Unobserved);
        }
        let occurrence = self
            .kernel
            .current_occurrence(literal)
            .ok_or(BoundaryError::StaleReason)?;
        if self
            .kernel
            .reason_for(occurrence)
            .map_err(BoundaryError::Reason)?
            .is_none()
        {
            return Err(BoundaryError::MissingReason);
        }
        self.pending_reasons.insert(number, occurrence);
        Ok(())
    }

    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> Result<i32, BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        let literal = self.decode(propagated_lit)?;
        let current = self
            .kernel
            .current_occurrence(literal)
            .ok_or(BoundaryError::StaleReason)?;
        let expected = *self
            .pending_reasons
            .get(&propagated_lit)
            .ok_or(BoundaryError::MissingReason)?;
        if current != expected {
            return Err(BoundaryError::StaleReason);
        }
        if self.reason_stream.is_none() {
            let evidence = self
                .kernel
                .reason_for(current)
                .map_err(BoundaryError::Reason)?
                .ok_or(BoundaryError::MissingReason)?;
            let mut remaining = evidence
                .operational_clause
                .iter()
                .copied()
                .map(|literal| self.encode(literal))
                .collect::<Result<VecDeque<_>, _>>()?;
            if !remaining.contains(&propagated_lit) {
                return Err(BoundaryError::MissingReason);
            }
            remaining.push_back(0);
            self.reason_stream = Some(ReasonStream {
                literal: propagated_lit,
                occurrence: current,
                remaining,
            });
        }
        let stream = self.reason_stream.as_mut().expect("reason stream");
        if stream.literal != propagated_lit || stream.occurrence != current {
            return Err(BoundaryError::StaleReason);
        }
        let next = stream.remaining.pop_front().expect("terminated stream");
        if next == 0 {
            self.reason_stream = None;
            self.pending_reasons.remove(&propagated_lit);
        }
        Ok(next)
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> Result<bool, BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        for &literal in model {
            self.decode(literal)?;
            if !self.observed.contains(&literal.abs()) {
                return Err(BoundaryError::Unobserved);
            }
        }
        if self.reject_next_model {
            self.reject_next_model = false;
            self.explanation_pending = true;
            self.events.push(Event::CandidateRejected(model.to_vec()));
            return Ok(false);
        }
        Ok(true)
    }

    fn queue_external_clause(
        &mut self,
        literals: &[i32],
        forgettable: bool,
    ) -> Result<(), BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        for &number in literals {
            self.decode(number)?;
            if !self.observed.contains(&number.abs()) {
                return Err(BoundaryError::Unobserved);
            }
        }
        let mut stream = VecDeque::from(literals.to_vec());
        stream.push_back(0);
        self.external_clauses.push_back((forgettable, stream));
        self.events.push(Event::ExternalClause(literals.to_vec()));
        self.explanation_pending = false;
        Ok(())
    }

    fn cb_has_external_clause(&self, is_forgettable: &mut bool) -> Result<bool, BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        let Some((forgettable, _)) = self.external_clauses.front() else {
            return Ok(false);
        };
        *is_forgettable = *forgettable;
        Ok(true)
    }

    fn cb_add_external_clause_lit(&mut self) -> Result<i32, BoundaryError> {
        if self.phase != Phase::Callback {
            return Err(BoundaryError::WrongPhase);
        }
        let (_, stream) = self
            .external_clauses
            .front_mut()
            .ok_or(BoundaryError::NoExternalClause)?;
        let next = stream.pop_front().ok_or(BoundaryError::NoExternalClause)?;
        if next == 0 {
            self.external_clauses.pop_front();
        }
        Ok(next)
    }

    fn add_static_clause(&mut self, literals: &[i32]) -> Result<(), BoundaryError> {
        if self.phase != Phase::Ready {
            return Err(BoundaryError::WrongPhase);
        }
        for &number in literals {
            self.decode(number)?;
        }
        self.events.push(Event::StaticClause(literals.to_vec()));
        Ok(())
    }
}

fn opposite(literal: Literal) -> Literal {
    Literal {
        negated: !literal.negated,
        ..literal
    }
}

fn atom(session: &mut Session, name: &str) -> Term {
    let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
    session.apply(declaration, &[]).unwrap()
}

fn checked(session: &mut Session, root: Term) -> CheckedEncoding {
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    check(
        Encoding::from_snapshot(snapshot.clone()).unwrap(),
        &snapshot,
    )
    .unwrap()
}

fn term_literal(checked: &CheckedEncoding, term: Term) -> Literal {
    checked.encoding().term_literal(term).unwrap()
}

#[test]
fn batched_events_delayed_literal_only_reason_and_reassignment() {
    let mut session = Session::new();
    let a = atom(&mut session, "a");
    let b = atom(&mut session, "b");
    let root = session.construct(Operator::And, &[a, b]).unwrap();
    let checked = checked(&mut session, root);
    let mut transcript = BoundaryTranscript::new(&checked);
    let a_num = transcript.number(term_literal(&checked, a).variable);
    let b_num = transcript.number(term_literal(&checked, b).variable);
    let root_num = transcript.number(term_literal(&checked, root).variable);
    for number in [a_num, b_num, root_num] {
        transcript.add_observed_var(number).unwrap();
    }
    transcript.start_solve().unwrap();
    assert_eq!(transcript.notify_new_decision_level(), Ok(1));
    transcript.decide(a_num).unwrap();
    transcript.decide(b_num).unwrap();
    assert_eq!(transcript.kernel.propagate(), Propagation::FixedPoint);
    assert_eq!(
        transcript.notify_assignment(&[b_num, a_num]),
        Err(BoundaryError::OutOfOrderNotification)
    );
    transcript
        .notify_assignment(&[a_num, b_num, root_num])
        .unwrap();
    transcript.record_propagation(root_num).unwrap();
    transcript.enter_callback().unwrap();
    let mut reason = Vec::new();
    loop {
        let literal = transcript.cb_add_reason_clause_lit(root_num).unwrap();
        reason.push(literal);
        if literal == 0 {
            break;
        }
    }
    assert!(reason.contains(&root_num));
    assert_eq!(reason.last(), Some(&0));
    transcript.leave_callback().unwrap();

    transcript.record_propagation(root_num).unwrap();
    let old = transcript
        .kernel
        .current_occurrence(term_literal(&checked, root))
        .unwrap();
    transcript.notify_backtrack(0).unwrap();
    transcript.notify_new_decision_level().unwrap();
    transcript.decide(a_num).unwrap();
    transcript.decide(b_num).unwrap();
    assert_eq!(transcript.kernel.propagate(), Propagation::FixedPoint);
    let new = transcript
        .kernel
        .current_occurrence(term_literal(&checked, root))
        .unwrap();
    assert_ne!(old, new);
    transcript.enter_callback().unwrap();
    assert_eq!(
        transcript.cb_add_reason_clause_lit(root_num),
        Err(BoundaryError::StaleReason)
    );
    transcript.record_propagation(root_num).unwrap();
    assert_ne!(transcript.cb_add_reason_clause_lit(root_num), Ok(0));
    assert_eq!(
        transcript.leave_callback(),
        Err(BoundaryError::IncompleteReason)
    );
    while transcript.cb_add_reason_clause_lit(root_num).unwrap() != 0 {}
    transcript.leave_callback().unwrap();
    assert!(transcript
        .events
        .iter()
        .any(|event| { matches!(event, Event::Backtrack(0, removed) if removed.contains(&old)) }));
}

#[test]
fn candidate_rejection_fresh_observation_and_clause_import() {
    let mut session = Session::new();
    let a = atom(&mut session, "a");
    let checked = checked(&mut session, a);
    let fresh = atom(&mut session, "fresh");
    let mut transcript = BoundaryTranscript::new(&checked);
    let a_num = transcript.number(term_literal(&checked, a).variable);
    transcript.add_observed_var(a_num).unwrap();
    transcript.start_solve().unwrap();
    transcript.enter_callback().unwrap();
    transcript.reject_next_model = true;
    assert_eq!(transcript.cb_check_found_model(&[a_num]), Ok(false));
    let fresh_num = transcript.number(Variable::Theory(
        crate::encoding::TheoryAtom::BooleanApplication(fresh),
    ));
    assert_eq!(
        transcript.leave_callback(),
        Err(BoundaryError::UnexplainedCandidate)
    );
    assert_eq!(
        transcript.queue_external_clause(&[a_num, fresh_num], false),
        Err(BoundaryError::Unobserved)
    );
    transcript.add_observed_var(fresh_num).unwrap();
    transcript.leave_callback().unwrap();
    assert!(transcript.events.contains(&Event::FreshAtom(fresh_num)));

    transcript.notify_new_decision_level().unwrap();
    transcript.decide(fresh_num).unwrap();
    transcript.notify_assignment(&[fresh_num]).unwrap();
    assert_eq!(
        transcript.remove_observed_var(fresh_num),
        Err(BoundaryError::Assigned)
    );
    transcript.notify_backtrack(0).unwrap();
    transcript.remove_observed_var(fresh_num).unwrap();

    transcript.enter_callback().unwrap();
    transcript.reject_next_model = true;
    assert_eq!(transcript.cb_check_found_model(&[a_num]), Ok(false));
    assert_eq!(
        transcript.add_static_clause(&[a_num]),
        Err(BoundaryError::WrongPhase)
    );
    transcript.queue_external_clause(&[a_num], true).unwrap();
    let mut forgettable = false;
    assert_eq!(
        transcript.cb_has_external_clause(&mut forgettable),
        Ok(true)
    );
    assert!(forgettable);
    assert_eq!(transcript.cb_add_external_clause_lit(), Ok(a_num));
    assert_eq!(transcript.cb_add_external_clause_lit(), Ok(0));
    assert_eq!(
        transcript.cb_has_external_clause(&mut forgettable),
        Ok(false)
    );
    transcript.leave_callback().unwrap();
    transcript.finish_solve().unwrap();
    transcript.add_static_clause(&[a_num]).unwrap();
    assert!(transcript
        .events
        .contains(&Event::ExternalClause(vec![a_num])));
}

#[test]
fn assumptions_expire_and_terminator_is_cooperative() {
    let mut session = Session::new();
    let truth = session.bool_const(true).unwrap();
    let checked = checked(&mut session, truth);
    let mut transcript = BoundaryTranscript::new(&checked);
    let truth_num = transcript.number(term_literal(&checked, truth).variable);
    let cancel = CancellationToken::new();
    transcript.connect_terminator(cancel.clone()).unwrap();
    assert_eq!(transcript.kernel.propagate(), Propagation::FixedPoint);
    transcript.assume(-truth_num).unwrap();
    transcript.start_solve().unwrap();
    assert_eq!(transcript.active_assumptions, vec![-truth_num]);
    transcript.notify_new_decision_level().unwrap();
    assert!(matches!(
        transcript.decide(-truth_num),
        Err(BoundaryError::Assignment(AssignmentError::Contradiction(_)))
    ));
    transcript.notify_backtrack(0).unwrap();
    transcript.finish_solve().unwrap();
    transcript.start_solve().unwrap();
    assert!(transcript.active_assumptions.is_empty());
    assert_eq!(transcript.kernel.propagate(), Propagation::FixedPoint);
    assert!(!transcript.terminate());
    cancel.cancel();
    assert!(transcript.terminate());
    assert_eq!(transcript.assume(truth_num), Err(BoundaryError::WrongPhase));
}

#[cfg(feature = "proofs")]
#[derive(Clone, Debug, Eq, PartialEq)]
enum ProofEvent {
    Original(i64, crate::encoding::ClauseId),
    Derived(i64, Vec<i64>),
    Delete(i64),
    Assumption(i32),
    ResetAssumptions,
    ConcludeUnknown,
}

#[cfg(feature = "proofs")]
#[derive(Default)]
struct ProofTranscript {
    ids: HashSet<i64>,
    events: Vec<ProofEvent>,
}

#[cfg(feature = "proofs")]
impl ProofTranscript {
    fn original(&mut self, kernel: &SatKernel, source: SatClauseId, id: i64) -> bool {
        let Some(origin) = kernel.proof_source(source) else {
            return false;
        };
        if !self.ids.insert(id) {
            return false;
        }
        self.events.push(ProofEvent::Original(id, origin));
        true
    }

    fn derived(&mut self, id: i64, antecedents: Vec<i64>) -> bool {
        if !antecedents.iter().all(|prior| self.ids.contains(prior)) || !self.ids.insert(id) {
            return false;
        }
        self.events.push(ProofEvent::Derived(id, antecedents));
        true
    }

    fn delete(&mut self, id: i64) -> bool {
        if !self.ids.contains(&id) {
            return false;
        }
        self.events.push(ProofEvent::Delete(id));
        true
    }
}

#[cfg(feature = "proofs")]
#[test]
fn proof_event_ids_and_incremental_query_order() {
    use crate::query::{ProofMode, SessionConfig};

    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let truth = session.bool_const(true).unwrap();
    let checked = checked(&mut session, truth);
    let mut transcript = BoundaryTranscript::new(&checked);
    let source = SatClauseId::Source(checked.encoding().clauses()[0].id);
    assert!(transcript.proof.original(&transcript.kernel, source, 17));
    assert!(!transcript.proof.original(&transcript.kernel, source, 17));
    assert!(!transcript.proof.derived(18, vec![99]));
    assert!(transcript.proof.derived(18, vec![17]));
    assert!(transcript.proof.delete(17));
    assert!(!transcript.proof.derived(17, vec![18]));
    let number = transcript.number(term_literal(&checked, truth).variable);
    transcript.proof.events.push(ProofEvent::Assumption(number));
    transcript.proof.events.push(ProofEvent::ResetAssumptions);
    transcript.proof.events.push(ProofEvent::ConcludeUnknown);
    assert_eq!(
        transcript.proof.events,
        vec![
            ProofEvent::Original(17, checked.encoding().clauses()[0].id),
            ProofEvent::Derived(18, vec![17]),
            ProofEvent::Delete(17),
            ProofEvent::Assumption(number),
            ProofEvent::ResetAssumptions,
            ProofEvent::ConcludeUnknown,
        ]
    );
}
