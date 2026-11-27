//! The parent's arbitration between the two workers of one check.
//!
//! [`Arbiter`] is a pure state machine: the function that owns the worker threads applies each
//! event and performs the returned commands. The arbiter starts no thread, reads no clock and
//! checks no evidence.

use std::sync::{Arc, OnceLock};

use crate::check_control::StopReason;

/// One of the two workers of a check.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum WorkerId {
    First,
    Second,
}

impl WorkerId {
    pub(crate) const BOTH: [Self; 2] = [Self::First, Self::Second];

    pub(crate) fn peer(self) -> Self {
        match self {
            Self::First => Self::Second,
            Self::Second => Self::First,
        }
    }

    /// The worker's place in [`Self::BOTH`].
    pub(super) fn index(self) -> usize {
        self as usize
    }
}

/// Why a worker's internal stop was requested.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum StopCause {
    /// The peer's candidate was selected.
    PeerWon,
    /// The peer exited.
    PeerExited,
    /// The check failed.
    CheckFailed,
    /// The parent observed the check's own stop.
    ExternalStop,
}

/// One worker's internal stop request, shared across threads. It is apart from the user's
/// cancellation token, and its first cause stays.
#[derive(Clone, Debug, Default)]
pub(crate) struct StopFlag(Arc<OnceLock<StopCause>>);

impl StopFlag {
    pub(crate) fn stop(&self, cause: StopCause) {
        let _ = self.0.set(cause);
    }

    pub(crate) fn cause(&self) -> Option<StopCause> {
        self.0.get().copied()
    }
}

/// The payload types of one check. The arbiter moves them and never looks inside.
pub(crate) trait Payloads {
    /// A lemma one worker offers the other.
    type Lemma;
    /// A worker's answer with its unchecked evidence.
    type Candidate;
    /// What a successful validation makes of a candidate.
    type Checked;
    /// Why a search or a validation reached no answer.
    type Reason;
    /// The cause of a checked rejection or of a fault.
    type Cause;
}

/// What a worker, the parent's validation or the check's control reports. One worker's events
/// are applied in the order the worker sent them.
#[cfg_attr(test, derive(Clone, Debug))]
pub(crate) enum WorkerEvent<P: Payloads> {
    LemmaOffered {
        from: WorkerId,
        lemma: P::Lemma,
    },
    /// The worker's one report: an answer to validate.
    Candidate {
        worker: WorkerId,
        candidate: P::Candidate,
    },
    /// The worker's one report: no answer.
    Unknown {
        worker: WorkerId,
        reason: P::Reason,
    },
    /// The worker's one report: a checked rejection or a consumed fault.
    Failure {
        worker: WorkerId,
        cause: P::Cause,
    },
    /// The worker's thread ended, by unwinding when `panicked`.
    Exited {
        worker: WorkerId,
        panicked: bool,
    },
    /// The one answer to a [`Command::Validate`].
    ValidationFinished(Validation<P::Checked, P::Reason, P::Cause>),
    /// The check's own control reported a stop.
    StopObserved(StopReason),
    /// The parent joined the worker's thread.
    Joined(WorkerId),
}

/// How the parent's validation of a candidate ended.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Validation<K, R, C> {
    Accepted(K),
    /// No verdict: the candidate gives no answer and vetoes nothing.
    Incomplete(R),
    /// The candidate's evidence was rejected.
    Rejected(C),
    /// The validation itself failed.
    Failed(C),
}

/// What the parent does next. The last four are results: a check gets exactly one, after both
/// joins.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum Command<P: Payloads> {
    /// Hand the lemma to the worker without waiting on it.
    Forward {
        to: WorkerId,
        lemma: P::Lemma,
    },
    /// Validate the candidate and report [`WorkerEvent::ValidationFinished`].
    Validate {
        worker: WorkerId,
        candidate: P::Candidate,
    },
    /// Request the worker's internal stop.
    Stop {
        worker: WorkerId,
        cause: StopCause,
    },
    /// Let the worker end its wait after its report.
    Release(WorkerId),
    /// Join both workers and report each [`WorkerEvent::Joined`].
    Join,
    Publish {
        worker: WorkerId,
        checked: P::Checked,
    },
    /// No worker answered; one entry per worker, in [`WorkerId::BOTH`] order.
    Unknown([NoAnswer<P::Reason>; 2]),
    /// The check's own stop, never a stop the arbiter requested.
    Stopped(StopReason),
    Veto(Failure<P::Cause>),
}

/// Why one worker gave no answer.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NoAnswer<R> {
    /// The reason of the worker's search or of its candidate's validation.
    Unknown(R),
    /// The arbiter had stopped the worker; the reason it reported afterwards is not the check's.
    Stopped(StopCause, Option<R>),
}

/// Why a check failed. The first failure of a check is the one reported.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Failure<C> {
    /// The worker reported a checked rejection or a consumed fault.
    Worker {
        worker: WorkerId,
        cause: C,
    },
    /// The validation rejected the evidence of the worker's candidate.
    Rejected {
        worker: WorkerId,
        cause: C,
    },
    /// The validation of the worker's candidate itself failed.
    Validation {
        worker: WorkerId,
        cause: C,
    },
    /// The worker exited by unwinding.
    Unwound(WorkerId),
    Refused(Refusal),
}

/// An event that cannot follow the events before it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Refusal {
    SecondReport(WorkerId),
    ReportAfterExit(WorkerId),
    SecondExit(WorkerId),
    /// A clean exit with no report and no stop before it.
    UnannouncedExit(WorkerId),
    /// A validation outcome while no validation ran.
    NoValidation,
    JoinBeforeExit(WorkerId),
    SecondJoin(WorkerId),
}

/// How the arbiter told a worker to end.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum End {
    Released,
    Stopped(StopCause),
}

#[cfg_attr(test, derive(Clone, Debug, Eq, Hash, PartialEq))]
struct Lifecycle<R> {
    reported: bool,
    no_answer: Option<NoAnswer<R>>,
    exited: bool,
    joined: bool,
    ended: Option<End>,
}

impl<R> Lifecycle<R> {
    fn new() -> Self {
        Self {
            reported: false,
            no_answer: None,
            exited: false,
            joined: false,
            ended: None,
        }
    }
}

/// Decides one check between two workers. A failure outranks the check's own stop, the stop
/// outranks a selected candidate, and nothing is the result before both workers were joined.
#[cfg_attr(test, derive(Clone, Debug, Eq, PartialEq))]
pub(crate) struct Arbiter<P: Payloads> {
    workers: [Lifecycle<P::Reason>; 2],
    /// The worker whose candidate the parent is validating.
    validating: Option<WorkerId>,
    /// The candidate that arrived during that validation.
    waiting: Option<(WorkerId, P::Candidate)>,
    selected: Option<(WorkerId, P::Checked)>,
    stop: Option<StopReason>,
    failure: Option<Failure<P::Cause>>,
    joining: bool,
    finished: bool,
}

impl<P: Payloads> Arbiter<P> {
    pub(crate) fn new() -> Self {
        Self {
            workers: [Lifecycle::new(), Lifecycle::new()],
            validating: None,
            waiting: None,
            selected: None,
            stop: None,
            failure: None,
            joining: false,
            finished: false,
        }
    }

    /// Applies one event and returns the parent's next commands, in order. After the result
    /// every event is ignored.
    pub(crate) fn apply(&mut self, event: WorkerEvent<P>) -> Vec<Command<P>> {
        let mut commands = Vec::new();
        if self.finished {
            return commands;
        }
        match event {
            WorkerEvent::LemmaOffered { from, lemma } => {
                let to = from.peer();
                let receiver = &self.workers[to.index()];
                if receiver.ended.is_none() && !receiver.exited {
                    commands.push(Command::Forward { to, lemma });
                }
                return commands;
            }
            WorkerEvent::Candidate { worker, candidate } => {
                if self.admit_report(worker, &mut commands) && !self.decided() {
                    if self.validating.is_some() {
                        self.waiting = Some((worker, candidate));
                    } else {
                        self.validate(worker, candidate, &mut commands);
                    }
                }
            }
            WorkerEvent::Unknown { worker, reason } => {
                if self.admit_report(worker, &mut commands) {
                    let lifecycle = &mut self.workers[worker.index()];
                    lifecycle.no_answer = Some(match lifecycle.ended {
                        Some(End::Stopped(cause)) => NoAnswer::Stopped(cause, Some(reason)),
                        Some(End::Released) | None => NoAnswer::Unknown(reason),
                    });
                }
            }
            WorkerEvent::Failure { worker, cause } => {
                if self.admit_report(worker, &mut commands) {
                    self.fail(Failure::Worker { worker, cause }, &mut commands);
                }
            }
            WorkerEvent::Exited { worker, panicked } => {
                let lifecycle = &mut self.workers[worker.index()];
                if std::mem::replace(&mut lifecycle.exited, true) {
                    self.refuse(Refusal::SecondExit(worker), &mut commands);
                } else if panicked {
                    self.fail(Failure::Unwound(worker), &mut commands);
                } else {
                    match (lifecycle.reported, lifecycle.ended) {
                        (true, _) => {}
                        (false, Some(End::Stopped(cause))) => {
                            lifecycle.no_answer = Some(NoAnswer::Stopped(cause, None));
                        }
                        (false, Some(End::Released) | None) => {
                            self.refuse(Refusal::UnannouncedExit(worker), &mut commands);
                        }
                    }
                    // Every exit stops the peer: what the peer reports next, it reports stopped.
                    self.end(
                        worker.peer(),
                        End::Stopped(StopCause::PeerExited),
                        &mut commands,
                    );
                }
            }
            WorkerEvent::ValidationFinished(outcome) => match self.validating.take() {
                None => self.refuse(Refusal::NoValidation, &mut commands),
                Some(worker) => match outcome {
                    Validation::Accepted(checked) => {
                        self.selected = Some((worker, checked));
                        self.end(worker, End::Released, &mut commands);
                        self.end(
                            worker.peer(),
                            End::Stopped(StopCause::PeerWon),
                            &mut commands,
                        );
                        self.join(&mut commands);
                    }
                    Validation::Incomplete(reason) => {
                        self.workers[worker.index()].no_answer = Some(NoAnswer::Unknown(reason));
                        if let Some((next, candidate)) = self.waiting.take() {
                            if !self.decided() {
                                self.validate(next, candidate, &mut commands);
                            }
                        }
                    }
                    Validation::Rejected(cause) => {
                        self.fail(Failure::Rejected { worker, cause }, &mut commands);
                    }
                    Validation::Failed(cause) => {
                        self.fail(Failure::Validation { worker, cause }, &mut commands);
                    }
                },
            },
            WorkerEvent::StopObserved(reason) => {
                self.stop.get_or_insert(reason);
                self.stop_both(StopCause::ExternalStop, &mut commands);
            }
            WorkerEvent::Joined(worker) => {
                let lifecycle = &mut self.workers[worker.index()];
                if std::mem::replace(&mut lifecycle.joined, true) {
                    self.refuse(Refusal::SecondJoin(worker), &mut commands);
                } else if !lifecycle.exited {
                    // Its exit follows the worker's report: without it a report may be unread.
                    self.refuse(Refusal::JoinBeforeExit(worker), &mut commands);
                }
            }
        }
        self.settle(&mut commands);
        commands
    }

    /// Whether no candidate can still become the result.
    fn decided(&self) -> bool {
        self.failure.is_some() || self.stop.is_some() || self.selected.is_some()
    }

    /// Records the worker's one report, or refuses a report that cannot follow its events.
    fn admit_report(&mut self, worker: WorkerId, commands: &mut Vec<Command<P>>) -> bool {
        let lifecycle = &mut self.workers[worker.index()];
        let refusal = if lifecycle.exited {
            Refusal::ReportAfterExit(worker)
        } else if lifecycle.reported {
            Refusal::SecondReport(worker)
        } else {
            lifecycle.reported = true;
            return true;
        };
        self.refuse(refusal, commands);
        false
    }

    fn validate(
        &mut self,
        worker: WorkerId,
        candidate: P::Candidate,
        commands: &mut Vec<Command<P>>,
    ) {
        self.validating = Some(worker);
        commands.push(Command::Validate { worker, candidate });
    }

    fn refuse(&mut self, refusal: Refusal, commands: &mut Vec<Command<P>>) {
        self.fail(Failure::Refused(refusal), commands);
    }

    fn fail(&mut self, failure: Failure<P::Cause>, commands: &mut Vec<Command<P>>) {
        self.failure.get_or_insert(failure);
        self.stop_both(StopCause::CheckFailed, commands);
    }

    fn stop_both(&mut self, cause: StopCause, commands: &mut Vec<Command<P>>) {
        for worker in WorkerId::BOTH {
            self.end(worker, End::Stopped(cause), commands);
        }
        self.join(commands);
    }

    /// Tells a worker to end, once, and never a worker that exited.
    fn end(&mut self, worker: WorkerId, end: End, commands: &mut Vec<Command<P>>) {
        let lifecycle = &mut self.workers[worker.index()];
        if lifecycle.ended.is_some() || lifecycle.exited {
            return;
        }
        lifecycle.ended = Some(end);
        commands.push(match end {
            End::Released => Command::Release(worker),
            End::Stopped(cause) => Command::Stop { worker, cause },
        });
    }

    fn join(&mut self, commands: &mut Vec<Command<P>>) {
        if !std::mem::replace(&mut self.joining, true) {
            commands.push(Command::Join);
        }
    }

    /// Releases two workers without an answer, and gives the result once both were joined.
    fn settle(&mut self, commands: &mut Vec<Command<P>>) {
        if self.workers.iter().all(|worker| worker.no_answer.is_some()) {
            for worker in WorkerId::BOTH {
                self.end(worker, End::Released, commands);
            }
            self.join(commands);
        }
        if !self.workers.iter().all(|worker| worker.joined) {
            return;
        }
        if let Some(result) = self.result() {
            self.finished = true;
            commands.push(result);
        }
    }

    fn result(&mut self) -> Option<Command<P>> {
        if let Some(failure) = self.failure.take() {
            return Some(Command::Veto(failure));
        }
        // A running validation may still reject its candidate.
        if self.validating.is_some() {
            return None;
        }
        if let Some(reason) = self.stop {
            return Some(Command::Stopped(reason));
        }
        if let Some((worker, checked)) = self.selected.take() {
            return Some(Command::Publish { worker, checked });
        }
        let [first, second] = &mut self.workers;
        first
            .no_answer
            .take()
            .zip(second.no_answer.take())
            .map(|(first, second)| Command::Unknown([first, second]))
    }
}

#[cfg(test)]
mod tests {
    use std::hash::{Hash, Hasher};

    use crate::engine::hash::FxHashSet;

    use super::*;

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct Probe;

    impl Payloads for Probe {
        type Lemma = u32;
        type Candidate = Answer;
        type Checked = Proof;
        type Reason = &'static str;
        type Cause = &'static str;
    }

    /// A candidate, named by its producer.
    #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
    struct Answer(WorkerId);

    #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
    struct Proof(u8);

    type Event = WorkerEvent<Probe>;
    type Action = Command<Probe>;

    const A: WorkerId = WorkerId::First;
    const B: WorkerId = WorkerId::Second;
    const CHECKED: Proof = Proof(7);

    fn candidate(worker: WorkerId) -> Event {
        WorkerEvent::Candidate {
            worker,
            candidate: Answer(worker),
        }
    }

    fn unknown(worker: WorkerId, reason: &'static str) -> Event {
        WorkerEvent::Unknown { worker, reason }
    }

    fn failure(worker: WorkerId, cause: &'static str) -> Event {
        WorkerEvent::Failure { worker, cause }
    }

    fn exited(worker: WorkerId) -> Event {
        WorkerEvent::Exited {
            worker,
            panicked: false,
        }
    }

    fn unwound(worker: WorkerId) -> Event {
        WorkerEvent::Exited {
            worker,
            panicked: true,
        }
    }

    fn joined(worker: WorkerId) -> Event {
        WorkerEvent::Joined(worker)
    }

    fn lemma(from: WorkerId) -> Event {
        WorkerEvent::LemmaOffered { from, lemma: 5 }
    }

    fn accepted() -> Event {
        WorkerEvent::ValidationFinished(Validation::Accepted(CHECKED))
    }

    fn undecided(reason: &'static str) -> Event {
        WorkerEvent::ValidationFinished(Validation::Incomplete(reason))
    }

    fn incomplete() -> Event {
        undecided("incomplete")
    }

    fn rejected() -> Event {
        WorkerEvent::ValidationFinished(Validation::Rejected("rejected"))
    }

    fn failed() -> Event {
        WorkerEvent::ValidationFinished(Validation::Failed("panic"))
    }

    fn stopped(reason: StopReason) -> Event {
        WorkerEvent::StopObserved(reason)
    }

    fn validate(worker: WorkerId) -> Action {
        Command::Validate {
            worker,
            candidate: Answer(worker),
        }
    }

    fn stop(worker: WorkerId, cause: StopCause) -> Action {
        Command::Stop { worker, cause }
    }

    fn publish(worker: WorkerId) -> Action {
        Command::Publish {
            worker,
            checked: CHECKED,
        }
    }

    fn refused(refusal: Refusal) -> Action {
        Command::Veto(Failure::Refused(refusal))
    }

    /// Applies the events in order and returns every command they produced.
    fn run(arbiter: &mut Arbiter<Probe>, events: impl IntoIterator<Item = Event>) -> Vec<Action> {
        events
            .into_iter()
            .flat_map(|event| arbiter.apply(event))
            .collect()
    }

    /// Both workers exit without unwinding and are joined.
    fn leave() -> [Event; 4] {
        [exited(A), exited(B), joined(A), joined(B)]
    }

    #[test]
    fn peer_is_the_other_worker() {
        assert_eq!(A.peer(), B);
        assert_eq!(B.peer(), A);
        assert_eq!(WorkerId::BOTH, [A, B]);
    }

    #[test]
    fn stop_flag_keeps_its_first_cause_for_every_handle() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<StopFlag>();
        let flag = StopFlag::default();
        let handle = flag.clone();
        assert_eq!(flag.cause(), None);
        std::thread::scope(|scope| {
            scope.spawn(|| handle.stop(StopCause::PeerExited));
        });
        assert_eq!(flag.cause(), Some(StopCause::PeerExited));
        flag.stop(StopCause::ExternalStop);
        assert_eq!(handle.cause(), Some(StopCause::PeerExited));
        assert_eq!(StopFlag::default().cause(), None);
    }

    #[test]
    fn first_unknown_leaves_the_peer_searching_and_its_answer_is_published() {
        let mut arbiter = Arbiter::new();
        assert_eq!(arbiter.apply(unknown(A, "incomplete")), vec![]);
        assert_eq!(
            arbiter.apply(lemma(A)),
            vec![Command::Forward { to: B, lemma: 5 }]
        );
        assert_eq!(arbiter.apply(candidate(B)), vec![validate(B)]);
        assert_eq!(
            arbiter.apply(accepted()),
            vec![
                Command::Release(B),
                stop(A, StopCause::PeerWon),
                Command::Join
            ]
        );
        assert_eq!(run(&mut arbiter, leave()), vec![publish(B)]);
    }

    #[test]
    fn two_unknowns_give_one_reasoned_unknown_after_both_joins() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [unknown(B, "second"), unknown(A, "first")]),
            vec![Command::Release(A), Command::Release(B), Command::Join]
        );
        assert_eq!(run(&mut arbiter, [exited(A), exited(B), joined(B)]), vec![]);
        assert_eq!(
            arbiter.apply(joined(A)),
            vec![Command::Unknown([
                NoAnswer::Unknown("first"),
                NoAnswer::Unknown("second")
            ])]
        );
    }

    #[test]
    fn second_candidate_waits_for_the_running_validation() {
        let mut arbiter = Arbiter::new();
        assert_eq!(arbiter.apply(candidate(B)), vec![validate(B)]);
        assert_eq!(arbiter.apply(candidate(A)), vec![]);
        assert_eq!(arbiter.apply(incomplete()), vec![validate(A)]);
        assert_eq!(
            arbiter.apply(incomplete()),
            vec![Command::Release(A), Command::Release(B), Command::Join]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Unknown([
                NoAnswer::Unknown("incomplete"),
                NoAnswer::Unknown("incomplete")
            ])]
        );
    }

    #[test]
    fn undecided_validation_leaves_the_peer_searching_and_its_later_candidate_is_published() {
        let mut arbiter = Arbiter::new();
        assert_eq!(arbiter.apply(candidate(A)), vec![validate(A)]);
        assert_eq!(arbiter.apply(undecided("no verdict")), vec![]);
        assert_eq!(
            arbiter.apply(lemma(A)),
            vec![Command::Forward { to: B, lemma: 5 }]
        );
        assert_eq!(arbiter.apply(candidate(B)), vec![validate(B)]);
        assert_eq!(
            arbiter.apply(accepted()),
            vec![
                Command::Release(B),
                stop(A, StopCause::PeerWon),
                Command::Join
            ]
        );
        assert_eq!(run(&mut arbiter, leave()), vec![publish(B)]);
    }

    #[test]
    fn undecided_validation_and_an_unknown_peer_give_one_reasoned_unknown() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), unknown(B, "searched")]);
        assert_eq!(
            arbiter.apply(undecided("no verdict")),
            vec![Command::Release(A), Command::Release(B), Command::Join]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Unknown([
                NoAnswer::Unknown("no verdict"),
                NoAnswer::Unknown("searched")
            ])]
        );
    }

    #[test]
    fn undecided_validations_of_both_candidates_give_one_reasoned_unknown() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(B), candidate(A)]);
        assert_eq!(arbiter.apply(undecided("second")), vec![validate(A)]);
        assert_eq!(
            arbiter.apply(undecided("first")),
            vec![Command::Release(A), Command::Release(B), Command::Join]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Unknown([
                NoAnswer::Unknown("first"),
                NoAnswer::Unknown("second")
            ])]
        );
    }

    #[test]
    fn undecided_validation_after_a_selection_is_refused() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(undecided("no verdict")), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![refused(Refusal::NoValidation)]
        );
    }

    #[test]
    fn first_accepted_candidate_is_selected_and_the_waiting_one_is_never_validated() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [candidate(A), candidate(B), accepted()]),
            vec![
                validate(A),
                Command::Release(A),
                stop(B, StopCause::PeerWon),
                Command::Join
            ]
        );
        assert_eq!(run(&mut arbiter, leave()), vec![publish(A)]);
    }

    #[test]
    fn candidate_after_a_selection_is_not_validated() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(candidate(B)), vec![]);
        assert_eq!(run(&mut arbiter, leave()), vec![publish(A)]);
    }

    #[test]
    fn nothing_is_published_before_both_workers_exited_and_were_joined() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        for event in [exited(A), joined(A), exited(B)] {
            assert_eq!(arbiter.apply(event), vec![]);
        }
        assert_eq!(arbiter.apply(joined(B)), vec![publish(A)]);
    }

    #[test]
    fn rejected_validation_vetoes_and_the_waiting_candidate_never_replaces_it() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [candidate(A), candidate(B), rejected()]),
            vec![
                validate(A),
                stop(A, StopCause::CheckFailed),
                stop(B, StopCause::CheckFailed),
                Command::Join
            ]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Rejected {
                worker: A,
                cause: "rejected"
            })]
        );
    }

    #[test]
    fn candidate_after_a_veto_is_not_validated() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), rejected()]);
        assert_eq!(arbiter.apply(candidate(B)), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Rejected {
                worker: A,
                cause: "rejected"
            })]
        );
    }

    #[test]
    fn worker_failure_vetoes_a_candidate_selected_before_it_arrived() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(failure(B, "fault")), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Worker {
                worker: B,
                cause: "fault"
            })]
        );
    }

    #[test]
    fn worker_failure_vetoes_a_candidate_accepted_after_it_arrived() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [candidate(A), failure(B, "fault")]),
            vec![
                validate(A),
                stop(A, StopCause::CheckFailed),
                stop(B, StopCause::CheckFailed),
                Command::Join
            ]
        );
        assert_eq!(arbiter.apply(accepted()), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Worker {
                worker: B,
                cause: "fault"
            })]
        );
    }

    #[test]
    fn first_failure_is_the_one_reported() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [failure(A, "first"), unwound(B), exited(A)]);
        assert_eq!(
            run(&mut arbiter, [joined(A), joined(B)]),
            vec![Command::Veto(Failure::Worker {
                worker: A,
                cause: "first"
            })]
        );
    }

    #[test]
    fn unwound_exit_stops_the_peer_and_vetoes() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            arbiter.apply(unwound(A)),
            vec![stop(B, StopCause::CheckFailed), Command::Join]
        );
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![Command::Veto(Failure::Unwound(A))]
        );
    }

    #[test]
    fn unwound_exit_vetoes_a_selected_candidate() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(unwound(B)), vec![]);
        assert_eq!(
            run(&mut arbiter, [exited(A), joined(A), joined(B)]),
            vec![Command::Veto(Failure::Unwound(B))]
        );
    }

    #[test]
    fn failed_validation_stops_both_workers_and_vetoes() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [candidate(A), failed()]),
            vec![
                validate(A),
                stop(A, StopCause::CheckFailed),
                stop(B, StopCause::CheckFailed),
                Command::Join
            ]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Validation {
                worker: A,
                cause: "panic"
            })]
        );
    }

    #[test]
    fn checks_own_stop_wins_over_a_selected_candidate() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(stopped(StopReason::Cancelled)), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Stopped(StopReason::Cancelled)]
        );
    }

    #[test]
    fn checks_own_stop_stops_both_workers_and_keeps_its_first_reason() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            arbiter.apply(stopped(StopReason::TimedOut)),
            vec![
                stop(A, StopCause::ExternalStop),
                stop(B, StopCause::ExternalStop),
                Command::Join
            ]
        );
        assert_eq!(arbiter.apply(stopped(StopReason::Cancelled)), vec![]);
        assert_eq!(arbiter.apply(candidate(A)), vec![]);
        assert_eq!(arbiter.apply(unknown(B, "stopped")), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Stopped(StopReason::TimedOut)]
        );
    }

    #[test]
    fn report_of_a_stopped_loser_is_not_the_checks_own_stop() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(arbiter.apply(unknown(B, "cancelled")), vec![]);
        assert_eq!(run(&mut arbiter, leave()), vec![publish(A)]);
    }

    #[test]
    fn exit_before_a_release_stops_the_peer_and_marks_its_later_report() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [unknown(A, "incomplete"), exited(A)]),
            vec![stop(B, StopCause::PeerExited)]
        );
        assert_eq!(arbiter.apply(unknown(B, "cancelled")), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![Command::Unknown([
                NoAnswer::Unknown("incomplete"),
                NoAnswer::Stopped(StopCause::PeerExited, Some("cancelled"))
            ])]
        );
    }

    #[test]
    fn stopped_worker_may_exit_without_a_report() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [unknown(A, "incomplete"), exited(A)]);
        assert_eq!(arbiter.apply(exited(B)), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [joined(A), joined(B)]),
            vec![Command::Unknown([
                NoAnswer::Unknown("incomplete"),
                NoAnswer::Stopped(StopCause::PeerExited, None)
            ])]
        );
    }

    #[test]
    fn reason_reported_before_a_stop_stays_the_workers_own() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [unknown(A, "own"), candidate(B), exited(B)]),
            vec![validate(B), stop(A, StopCause::PeerExited)]
        );
        assert_eq!(arbiter.apply(incomplete()), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [exited(A), joined(A), joined(B)]),
            vec![Command::Unknown([
                NoAnswer::Unknown("own"),
                NoAnswer::Unknown("incomplete")
            ])]
        );
    }

    #[test]
    fn candidate_of_a_worker_that_exited_early_is_still_validated_and_published() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [candidate(A), exited(A)]),
            vec![validate(A), stop(B, StopCause::PeerExited)]
        );
        assert_eq!(arbiter.apply(accepted()), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![publish(A)]
        );
    }

    #[test]
    fn failure_outranks_the_checks_own_stop() {
        let mut arbiter = Arbiter::new();
        run(
            &mut arbiter,
            [stopped(StopReason::Cancelled), failure(A, "fault")],
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Veto(Failure::Worker {
                worker: A,
                cause: "fault"
            })]
        );
    }

    #[test]
    fn result_waits_for_the_running_validation() {
        for (outcome, result) in [
            (
                rejected(),
                Command::Veto(Failure::Rejected {
                    worker: A,
                    cause: "rejected",
                }),
            ),
            (incomplete(), Command::Stopped(StopReason::Cancelled)),
            (accepted(), Command::Stopped(StopReason::Cancelled)),
        ] {
            let mut arbiter = Arbiter::new();
            assert_eq!(
                run(&mut arbiter, [candidate(A), stopped(StopReason::Cancelled)]),
                vec![
                    validate(A),
                    stop(A, StopCause::ExternalStop),
                    stop(B, StopCause::ExternalStop),
                    Command::Join
                ]
            );
            assert_eq!(run(&mut arbiter, leave()), vec![]);
            assert_eq!(arbiter.apply(outcome), vec![result]);
        }
    }

    #[test]
    fn waiting_candidate_is_not_validated_after_the_checks_own_stop() {
        let mut arbiter = Arbiter::new();
        run(
            &mut arbiter,
            [candidate(A), candidate(B), stopped(StopReason::TimedOut)],
        );
        assert_eq!(arbiter.apply(incomplete()), vec![]);
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![Command::Stopped(StopReason::TimedOut)]
        );
    }

    #[test]
    fn result_ignores_every_later_event() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [candidate(A), accepted()]);
        assert_eq!(run(&mut arbiter, leave()), vec![publish(A)]);
        let finished = arbiter.clone();
        for event in alphabet().into_iter().chain([lemma(A), lemma(B)]) {
            assert_eq!(arbiter.apply(event), vec![]);
            assert_eq!(arbiter, finished);
        }
    }

    #[test]
    fn second_report_of_a_worker_is_refused() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            run(&mut arbiter, [unknown(A, "first"), unknown(A, "second")]),
            vec![
                stop(A, StopCause::CheckFailed),
                stop(B, StopCause::CheckFailed),
                Command::Join
            ]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![refused(Refusal::SecondReport(A))]
        );
    }

    #[test]
    fn failure_report_of_a_worker_that_already_reported_is_refused() {
        let mut arbiter = Arbiter::new();
        run(
            &mut arbiter,
            [unknown(A, "incomplete"), failure(A, "fault")],
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![refused(Refusal::SecondReport(A))]
        );
    }

    #[test]
    fn candidate_of_a_worker_that_exited_is_refused() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [unknown(A, "incomplete"), exited(A)]);
        assert_eq!(arbiter.apply(candidate(A)), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![refused(Refusal::ReportAfterExit(A))]
        );
    }

    #[test]
    fn second_exit_of_a_worker_is_refused() {
        let mut arbiter = Arbiter::new();
        run(&mut arbiter, [unknown(A, "incomplete"), exited(A)]);
        assert_eq!(arbiter.apply(exited(A)), vec![Command::Join]);
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![refused(Refusal::SecondExit(A))]
        );
    }

    #[test]
    fn exit_without_a_report_or_a_stop_is_refused() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            arbiter.apply(exited(A)),
            vec![stop(B, StopCause::CheckFailed), Command::Join]
        );
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(A), joined(B)]),
            vec![refused(Refusal::UnannouncedExit(A))]
        );
    }

    #[test]
    fn validation_outcome_without_a_validation_is_refused() {
        let mut arbiter = Arbiter::new();
        assert_eq!(
            arbiter.apply(accepted()),
            vec![
                stop(A, StopCause::CheckFailed),
                stop(B, StopCause::CheckFailed),
                Command::Join
            ]
        );
        assert_eq!(
            run(&mut arbiter, leave()),
            vec![refused(Refusal::NoValidation)]
        );
    }

    #[test]
    fn join_of_a_worker_whose_exit_was_not_seen_is_refused() {
        let mut arbiter = Arbiter::new();
        run(
            &mut arbiter,
            [candidate(A), accepted(), exited(A), joined(A)],
        );
        assert_eq!(
            arbiter.apply(joined(B)),
            vec![refused(Refusal::JoinBeforeExit(B))]
        );
    }

    #[test]
    fn second_join_of_a_worker_is_refused() {
        let mut arbiter = Arbiter::new();
        run(
            &mut arbiter,
            [unknown(A, "first"), unknown(B, "second"), exited(A)],
        );
        assert_eq!(run(&mut arbiter, [joined(A), joined(A)]), vec![]);
        assert_eq!(
            run(&mut arbiter, [exited(B), joined(B)]),
            vec![refused(Refusal::SecondJoin(A))]
        );
    }

    #[test]
    fn lemma_reaches_only_a_peer_that_was_not_told_to_end_and_did_not_exit() {
        let mut searching = Arbiter::new();
        assert_eq!(
            searching.apply(lemma(B)),
            vec![Command::Forward { to: A, lemma: 5 }]
        );
        assert_eq!(searching, Arbiter::new());

        let mut selected = Arbiter::new();
        run(&mut selected, [candidate(A), accepted()]);
        let mut exited_early = Arbiter::new();
        run(&mut exited_early, [unknown(B, "incomplete"), exited(B)]);
        for (mut arbiter, from) in [(selected.clone(), A), (selected, B), (exited_early, A)] {
            let before = arbiter.clone();
            assert_eq!(arbiter.apply(lemma(from)), vec![]);
            assert_eq!(arbiter, before);
        }
    }

    /// Every event that can change the arbitration, with one payload each.
    fn alphabet() -> Vec<Event> {
        let mut events = Vec::new();
        for worker in WorkerId::BOTH {
            events.extend([
                candidate(worker),
                unknown(worker, "unknown"),
                failure(worker, "fault"),
                exited(worker),
                unwound(worker),
                joined(worker),
            ]);
        }
        events.extend([
            accepted(),
            incomplete(),
            rejected(),
            failed(),
            stopped(StopReason::Cancelled),
        ]);
        events
    }

    /// What the events and commands of one run have shown, kept apart from the arbiter's state.
    #[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
    struct Seen {
        offered: [bool; 2],
        gone: [bool; 2],
        joined: [bool; 2],
        ended: [bool; 2],
        validated: [bool; 2],
        validating: Option<WorkerId>,
        accepted: Option<WorkerId>,
        reported: [bool; 2],
        stopped: [bool; 2],
        veto: bool,
        refused: bool,
        stop: bool,
        join: bool,
        result: Option<Outcome>,
    }

    #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
    enum Outcome {
        Published,
        Unknown,
        Stopped,
        Vetoed,
    }

    impl Seen {
        /// Checks one step of a run against the arbitration rules and records it. `run` names
        /// the run in a failure.
        fn step(
            &mut self,
            before: &Arbiter<Probe>,
            event: &Event,
            after: &Arbiter<Probe>,
            commands: &[Action],
            run: &dyn std::fmt::Debug,
        ) {
            if self.result.is_some() {
                assert!(commands.is_empty() && after == before, "{run:?}");
                return;
            }
            if let WorkerEvent::LemmaOffered { from, lemma } = event {
                let to = from.peer();
                let live = !self.ended[to.index()] && !self.gone[to.index()];
                let forward = [Command::Forward { to, lemma: *lemma }];
                assert_eq!(commands, &forward[..usize::from(live)], "{run:?}");
                assert!(after == before, "{run:?}");
                return;
            }
            match event {
                WorkerEvent::Candidate { worker, .. }
                | WorkerEvent::Unknown { worker, .. }
                | WorkerEvent::Failure { worker, .. } => {
                    let index = worker.index();
                    self.refused |= self.gone[index];
                    self.refused |= std::mem::replace(&mut self.reported[index], true);
                    self.offered[index] |= matches!(event, WorkerEvent::Candidate { .. });
                    self.veto |= matches!(event, WorkerEvent::Failure { .. });
                }
                WorkerEvent::Exited { worker, panicked } => {
                    let index = worker.index();
                    self.refused |= !panicked && !self.reported[index] && !self.stopped[index];
                    self.refused |= std::mem::replace(&mut self.gone[index], true);
                    self.veto |= panicked;
                }
                WorkerEvent::ValidationFinished(outcome) => {
                    let validated = self.validating.take();
                    self.refused |= validated.is_none();
                    match outcome {
                        Validation::Accepted(_) => self.accepted = self.accepted.or(validated),
                        Validation::Incomplete(_) => {}
                        Validation::Rejected(_) | Validation::Failed(_) => self.veto = true,
                    }
                }
                WorkerEvent::StopObserved(_) => self.stop = true,
                WorkerEvent::Joined(worker) => {
                    let index = worker.index();
                    self.refused |= !self.gone[index];
                    self.refused |= std::mem::replace(&mut self.joined[index], true);
                }
                WorkerEvent::LemmaOffered { .. } => {}
            }
            let failed = self.veto || self.refused;
            let undecided = !failed && !self.stop;
            for command in commands {
                assert!(self.result.is_none(), "{run:?}");
                match command {
                    Command::Forward { .. } => panic!("{run:?}"),
                    Command::Validate { worker, candidate } => {
                        let index = worker.index();
                        assert!(self.offered[index] && !self.validated[index], "{run:?}");
                        assert!(self.validating.is_none() && undecided, "{run:?}");
                        assert!(self.accepted.is_none(), "{run:?}");
                        assert_eq!(*candidate, Answer(*worker), "{run:?}");
                        self.validated[index] = true;
                        self.validating = Some(*worker);
                    }
                    Command::Stop { worker, cause } => {
                        self.end(*worker, run);
                        self.stopped[worker.index()] = true;
                        let allowed = match cause {
                            StopCause::PeerWon => self.accepted == Some(worker.peer()),
                            StopCause::PeerExited => self.gone[worker.peer().index()],
                            StopCause::CheckFailed => failed,
                            StopCause::ExternalStop => self.stop,
                        };
                        assert!(allowed, "{run:?}");
                    }
                    Command::Release(worker) => self.end(*worker, run),
                    Command::Join => assert!(!std::mem::replace(&mut self.join, true), "{run:?}"),
                    Command::Publish { worker, checked } => {
                        assert!(undecided && self.gone == [true; 2], "{run:?}");
                        assert_eq!(self.accepted, Some(*worker), "{run:?}");
                        assert_eq!(*checked, CHECKED, "{run:?}");
                        self.result = Some(Outcome::Published);
                    }
                    Command::Unknown(_) => {
                        assert!(undecided && self.gone == [true; 2], "{run:?}");
                        assert_eq!(self.accepted, None, "{run:?}");
                        self.result = Some(Outcome::Unknown);
                    }
                    Command::Stopped(_) => {
                        assert!(self.stop && !failed, "{run:?}");
                        self.result = Some(Outcome::Stopped);
                    }
                    Command::Veto(failure) => {
                        let refusal = matches!(failure, Failure::Refused(_));
                        assert!(if refusal { self.refused } else { self.veto }, "{run:?}");
                        self.result = Some(Outcome::Vetoed);
                    }
                }
            }
            let joined = self.joined == [true; 2];
            let awaited = self.validating.is_some() && !failed;
            assert_eq!(self.result.is_some(), joined && !awaited, "{run:?}");
        }

        fn end(&mut self, worker: WorkerId, run: &dyn std::fmt::Debug) {
            let index = worker.index();
            assert!(!self.gone[index], "{run:?}");
            assert!(!std::mem::replace(&mut self.ended[index], true), "{run:?}");
        }
    }

    /// The length of the longest enumerated run: the shortest run that publishes has six events.
    const RUN_LENGTH: usize = 6;

    fn enumerate(
        arbiter: &Arbiter<Probe>,
        seen: &Seen,
        events: &[Event],
        run: &mut Vec<Event>,
        results: &mut [u64; 4],
    ) -> u64 {
        let mut runs = 0;
        for event in events {
            let mut next = arbiter.clone();
            let mut seen = seen.clone();
            let commands = next.apply(event.clone());
            run.push(event.clone());
            let finished = seen.result.is_some();
            seen.step(arbiter, event, &next, &commands, run);
            if let (false, Some(outcome)) = (finished, seen.result) {
                results[outcome as usize] += 1;
            }
            runs += 1;
            if run.len() < RUN_LENGTH {
                runs += enumerate(&next, &seen, events, run, results);
            }
            run.pop();
        }
        runs
    }

    #[test]
    fn every_run_of_up_to_six_events_keeps_the_arbitration_rules() {
        let events = alphabet();
        let mut results = [0; 4];
        let runs = enumerate(
            &Arbiter::new(),
            &Seen::default(),
            &events,
            &mut Vec::new(),
            &mut results,
        );
        let expected: u64 = (1..=RUN_LENGTH as u32)
            .map(|length| (events.len() as u64).pow(length))
            .sum();
        assert_eq!(runs, expected);
        assert!(results.iter().all(|&count| count > 0), "{results:?}");
        println!(
            "{runs} runs of up to {RUN_LENGTH} of {} events; published, unknown, stopped, vetoed: {results:?}",
            events.len()
        );
    }

    impl Hash for Arbiter<Probe> {
        fn hash<H: Hasher>(&self, state: &mut H) {
            // `StopReason` has no `Hash`; the runs below observe one reason only.
            self.stop.is_some().hash(state);
            self.workers.hash(state);
            self.validating.hash(state);
            self.waiting.hash(state);
            self.selected.hash(state);
            self.failure.hash(state);
            self.joining.hash(state);
            self.finished.hash(state);
        }
    }

    #[test]
    fn every_reachable_state_keeps_the_arbitration_rules() {
        let events: Vec<_> = alphabet().into_iter().chain([lemma(A), lemma(B)]).collect();
        let start = (Arbiter::new(), Seen::default());
        let mut known = FxHashSet::default();
        known.insert(start.clone());
        let mut open = vec![start];
        let mut results = [0; 4];
        while let Some((arbiter, seen)) = open.pop() {
            for event in &events {
                let mut next = arbiter.clone();
                let mut after = seen.clone();
                let commands = next.apply(event.clone());
                after.step(&arbiter, event, &next, &commands, &(&arbiter, event));
                if let (None, Some(outcome)) = (seen.result, after.result) {
                    results[outcome as usize] += 1;
                }
                let state = (next, after);
                if known.insert(state.clone()) {
                    open.push(state);
                }
            }
        }
        assert!(results.iter().all(|&count| count > 0), "{results:?}");
        println!(
            "{} reachable states under {} events; published, unknown, stopped, vetoed: {results:?}",
            known.len(),
            events.len()
        );
    }
}
