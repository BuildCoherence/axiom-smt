//! The check of an admitted query by two checked workers.
//!
//! Tests alone reach this entry: every check a user can ask for keeps one worker. The two workers
//! decide the query over one worker base and exchange the theory lemmas their checkers accept.
//! The session validates a worker's answer through the function its own check calls, and commits
//! one result after both workers were joined.

use std::sync::mpsc::{Receiver, SyncSender};
use std::sync::Arc;

use super::*;
use crate::certify::{TransientCertificateFailure, UnsatEvidenceLevel};
use crate::engine::encode::worker_check::{solve_checked_from_base, worker_count};
use crate::engine::encode::{build_worker_base, solve_checked};
use crate::engine::worker::base::WorkerBase;
use crate::engine::worker::coordinator::{Failure, NoAnswer, Payloads, Validation, WorkerId};
use crate::engine::worker::exchange::{LemmaExchange, SharedLemma};
use crate::engine::worker::scoped::{run_two_workers, Outcome, Report, Seat};

#[path = "two_worker_tests.rs"]
mod two_worker_tests;

type Decision = Result<FinalDecision, ProducerFailure<FinalizeError>>;

/// What the two workers of a session's check and the session hand each other.
struct SessionCheck;

impl Payloads for SessionCheck {
    type Lemma = SharedLemma;
    type Candidate = WorkerAnswer;
    type Checked = ProposedResult;
    type Reason = UnknownReason;
    type Cause = Veto;
}

/// A worker's SAT or UNSAT answer with the evidence its checker accepted and its counters.
struct WorkerAnswer {
    answer: EngineAnswer<TransientCertificateFailure>,
    evidence: Option<UnsatEvidenceLevel>,
    stats: EngineStats,
}

/// Why a check publishes no worker's answer.
enum Veto {
    /// A worker's answer that is no candidate. The session's own function decides it.
    Answer(Box<EngineAnswer<TransientCertificateFailure>>),
    /// The decision of the session's own function on a worker's candidate.
    Decision(Decision),
}

/// Reports a worker's answer. A SAT or UNSAT answer is a candidate, a stop or incomplete reasoning
/// is no answer, and a rejected artifact or a certificate failure fails the check.
fn report(
    answer: EngineAnswer<TransientCertificateFailure>,
    evidence: Option<UnsatEvidenceLevel>,
    stats: EngineStats,
) -> Report<SessionCheck> {
    match answer {
        EngineAnswer::Sat(_) | EngineAnswer::Unsat(_) => Report::Candidate(WorkerAnswer {
            answer,
            evidence,
            stats,
        }),
        EngineAnswer::Stopped(reason) => Report::Unknown(UnknownReason::Stopped(reason)),
        EngineAnswer::Incomplete => Report::Unknown(UnknownReason::IncompleteReasoning),
        EngineAnswer::Rejected(_) | EngineAnswer::CertificateFailure(_) => {
            Report::Failure(Veto::Answer(Box::new(answer)))
        }
    }
}

/// The second worker's exchange under a member order of its own, and whether it has one. An
/// exchange of this tree can ask for no order, so both workers take the members of an orbit
/// alike, and this function alone changes when an exchange can ask.
fn other_member_order(exchange: LemmaExchange) -> (LemmaExchange, bool) {
    (
        exchange.with_member_order(crate::engine::symmetry::MemberOrder::Descending),
        true,
    )
}

/// The exchange of `worker`, which sends to `outbox` and takes from `inbox`.
fn worker_exchange(
    base: &WorkerBase,
    worker: WorkerId,
    outbox: SyncSender<SharedLemma>,
    inbox: Receiver<SharedLemma>,
) -> LemmaExchange {
    let exchange = LemmaExchange::exporting(base, outbox).with_inbox(inbox);
    match worker {
        WorkerId::First => exchange,
        WorkerId::Second => other_member_order(exchange).0,
    }
}

/// One worker's run. The worker decides the base's query under its own control, offers its
/// accepted theory lemmas to its peer and takes the peer's.
fn checked_worker(
    base: &WorkerBase,
    snapshot: &QuerySnapshot,
    seat: Seat<'_, SharedLemma>,
) -> Report<SessionCheck> {
    let mut stats = EngineStats::default();
    let mut exchange = worker_exchange(base, seat.worker, seat.outbox, seat.inbox);
    let (answer, evidence) =
        solve_checked_from_base(base, snapshot, seat.control, &mut stats, &mut exchange)
            .expect("the base was built from this snapshot");
    report(answer, evidence, stats)
}

/// What the decision of the session's own function says about a worker's candidate. An answer
/// the function leaves unknown is no verdict, and a stopped validation is none either.
fn validation(decision: Decision) -> Validation<ProposedResult, UnknownReason, Veto> {
    match decision {
        Ok(FinalDecision::Proposed(ProposedResult {
            kind: ResultKind::Unknown(reason),
            ..
        })) => Validation::Incomplete(reason),
        Ok(FinalDecision::Proposed(proposal)) => Validation::Accepted(proposal),
        Err(ProducerFailure::Stopped(reason)) => {
            Validation::Incomplete(UnknownReason::Stopped(reason))
        }
        vetoed => Validation::Rejected(Veto::Decision(vetoed)),
    }
}

/// The reason of a check that no worker answered: the first reason a worker gave of its own, in
/// the workers' order. A reason given under the run's internal stop is not the check's.
fn unanswered(reasons: [NoAnswer<UnknownReason>; 2]) -> UnknownReason {
    let own = |reason| match reason {
        NoAnswer::Unknown(reason) => Some(reason),
        NoAnswer::Stopped(..) => None,
    };
    reasons
        .into_iter()
        .find_map(own)
        .unwrap_or(UnknownReason::IncompleteReasoning)
}

impl Session {
    /// Completes an admitted check with two checked workers and commits one result. A check that
    /// is not ready, or whose [`worker_count`] for `requested` is one, is the session's own check.
    /// Each worker's thread has `stack` bytes.
    pub(super) fn check_prepared_by_workers(
        &mut self,
        prepared: PreparedCheck,
        requested: UnsatEvidenceLevel,
        stack: usize,
    ) -> Result<CheckStatus, CheckError> {
        self.check_prepared_by(prepared, requested, stack, checked_worker)
    }

    /// [`Self::check_prepared_by_workers`] with `work` as each worker's run.
    fn check_prepared_by(
        &mut self,
        prepared: PreparedCheck,
        requested: UnsatEvidenceLevel,
        stack: usize,
        work: impl Fn(&WorkerBase, &QuerySnapshot, Seat<'_, SharedLemma>) -> Report<SessionCheck> + Sync,
    ) -> Result<CheckStatus, CheckError> {
        let two_workers = prepared
            .snapshot()
            .is_some_and(|snapshot| worker_count(snapshot, requested) == 2);
        if !two_workers {
            return self.check_prepared(prepared);
        }
        self.reclaim_check_remains();
        self.ensure_usable()?;
        self.ensure_current_prepared_check(&prepared)
            .map_err(FinalizeError::Session)?;
        let started = Instant::now();
        let mut stats = CheckStats {
            prepare_time: prepared.prepare_time,
            ..CheckStats::default()
        };
        let tag = prepared.admission.result_tag();
        let (snapshot, control) = prepared
            .into_ready()
            .expect("a check with a snapshot is ready");
        let decision =
            Self::propose_by_workers(&Arc::new(snapshot), &control, &mut stats, stack, work);
        self.finalize_decision(tag, Some(&control), stats, started, decision, |_| {})
            .map_err(CheckError::from)
    }

    /// Proposes the decision of a check from its two workers. The check keeps one worker, on the
    /// calling thread, when its base cannot be built or startup fails without a worker failure
    /// or unwinding.
    fn propose_by_workers(
        snapshot: &Arc<QuerySnapshot>,
        control: &CheckControl,
        stats: &mut CheckStats,
        stack: usize,
        work: impl Fn(&WorkerBase, &QuerySnapshot, Seat<'_, SharedLemma>) -> Report<SessionCheck> + Sync,
    ) -> Decision {
        let propose = |stats: &mut CheckStats, answer, evidence| {
            Self::propose_checked_decision(
                QuerySnapshot::clone(snapshot),
                control,
                stats,
                answer,
                evidence,
            )
        };
        let base = build_worker_base(Arc::clone(snapshot), control).ok();
        let outcome = base.and_then(|base| {
            let validate = |_, candidate: WorkerAnswer| {
                stats.engine = Some(candidate.stats);
                validation(propose(stats, candidate.answer, candidate.evidence))
            };
            let work = |seat: Seat<'_, SharedLemma>| work(&base, snapshot, seat);
            run_two_workers::<SessionCheck, _, _>(control, [stack; 2], work, validate).ok()
        });
        match outcome {
            None => {
                let engine = stats.engine.insert(EngineStats::default());
                let (answer, evidence) = solve_checked(snapshot, control, engine);
                propose(stats, answer, evidence)
            }
            Some(outcome) => Self::decision_of(outcome, |answer| propose(stats, answer, None)),
        }
    }

    /// The decision of a two-worker run's outcome. `decide` gives the session's own decision on a
    /// worker's answer that is no candidate.
    fn decision_of(
        outcome: Outcome<SessionCheck>,
        decide: impl FnOnce(EngineAnswer<TransientCertificateFailure>) -> Decision,
    ) -> Decision {
        match outcome {
            Outcome::Published { checked, .. } => Ok(FinalDecision::Proposed(checked)),
            Outcome::Unknown(reasons) => Ok(FinalDecision::Proposed(ProposedResult::new(
                ResultKind::Unknown(unanswered(reasons)),
            ))),
            Outcome::Stopped(reason) => Err(ProducerFailure::Stopped(reason)),
            Outcome::Vetoed { failure, panic } => match failure {
                Failure::Worker { cause, .. }
                | Failure::Rejected { cause, .. }
                | Failure::Validation { cause, .. } => match cause {
                    Veto::Answer(answer) => decide(*answer),
                    Veto::Decision(decision) => decision,
                },
                Failure::Unwound(worker) => std::panic::resume_unwind(
                    panic.unwrap_or_else(|| Box::new(format!("{worker:?} of the check unwound"))),
                ),
                Failure::Refused(refusal) => {
                    unreachable!(
                        "the scoped run gives its arbiter no impossible event: {refusal:?}"
                    )
                }
            },
        }
    }
}
