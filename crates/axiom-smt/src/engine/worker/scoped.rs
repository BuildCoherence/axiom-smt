//! The scoped run of the two workers of one check.
//!
//! [`run_two_workers`] is the one function that owns worker threads. It applies each event to an
//! [`Arbiter`], performs the arbiter's commands in their order and joins every started worker
//! before returning. Lemmas go from worker to worker through one bounded queue each way.

use std::any::Any;
use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::mpsc::{sync_channel, Receiver, SyncSender};
use std::thread::{Builder, ScopedJoinHandle};
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::query::CancellationToken;

use super::coordinator::{
    Arbiter, Command, Failure, NoAnswer, Payloads, StopCause, StopFlag, Validation, WorkerEvent,
    WorkerId,
};

/// The signals of one check: each worker sends its one report and its exit, so no send waits.
const SIGNALS: usize = 2 * WorkerId::BOTH.len();

/// The lemmas a worker's inbox holds. A full inbox refuses the peer's next lemma.
pub(crate) const LEMMA_QUEUE: usize = 8;

/// How long the parent waits for a worker's signal before it polls the check's control again.
#[allow(clippy::disallowed_methods, reason = "S B270")]
const PARENT_POLL: Duration = Duration::from_millis(1);

const THREAD_NAMES: [&str; 2] = ["axiom-worker-1", "axiom-worker-2"];

/// A worker's one report.
pub(crate) enum Report<P: Payloads> {
    /// An answer for the parent to validate.
    Candidate(P::Candidate),
    /// No answer.
    Unknown(P::Reason),
    /// A checked rejection or a consumed fault.
    Failure(P::Cause),
}

/// What the run hands one worker's thread.
pub(crate) struct Seat<'a, L> {
    pub(crate) worker: WorkerId,
    /// The thread's own control of the check. It measures the check's timeout from the check's
    /// start and reads the check's memory signal; its cancellation is the worker's internal stop,
    /// never the user's token.
    pub(crate) control: &'a CheckControl,
    /// Puts a lemma into the peer's inbox. A full inbox refuses it, and so does the inbox of a
    /// peer that dropped its end.
    pub(crate) outbox: SyncSender<L>,
    /// Gives the lemmas the peer offered. A worker takes them without waiting: no stop ends a
    /// wait on this end.
    pub(crate) inbox: Receiver<L>,
    stop: &'a InternalStop,
}

impl<L> Seat<'_, L> {
    /// Why the worker's internal stop was requested, once it was.
    pub(crate) fn stop_cause(&self) -> Option<StopCause> {
        self.stop.flag.cause()
    }
}

/// How a two-worker check ended: one result after every started worker was joined.
#[cfg_attr(test, derive(Debug))]
pub(crate) enum Outcome<P: Payloads> {
    /// The first candidate the parent's validation accepted.
    Published {
        worker: WorkerId,
        checked: P::Checked,
    },
    /// No worker answered; one entry per worker, in [`WorkerId::BOTH`] order.
    Unknown([NoAnswer<P::Reason>; 2]),
    /// The check's own stop, never a worker's internal one.
    Stopped(StopReason),
    /// The check failed and publishes nothing. `panic` is what the worker panicked with when the
    /// failure is that worker's unwinding.
    Vetoed {
        failure: Failure<P::Cause>,
        panic: Option<Box<dyn Any + Send>>,
    },
}

/// Why a two-worker check began no arbitration.
#[cfg_attr(test, derive(Debug))]
pub(crate) enum RunError {
    /// The check's control runs on a test clock, which no worker thread can share.
    TestClock,
    /// A thread did not start; cleanup stopped and joined started workers without finding a
    /// failure or unwinding.
    Spawn {
        worker: WorkerId,
        error: std::io::Error,
    },
}

/// One worker's internal stop: the cause on record and the token the worker's control observes.
#[derive(Default)]
struct InternalStop {
    flag: StopFlag,
    token: CancellationToken,
}

impl InternalStop {
    fn stop(&self, cause: StopCause) {
        // The cause first: a worker that finds its token set finds why.
        self.flag.stop(cause);
        self.token.cancel();
    }
}

/// What a worker's thread tells the parent.
enum Signal<P: Payloads> {
    Report(Report<P>),
    Exited { panicked: bool },
}

fn event<P: Payloads>(worker: WorkerId, signal: Signal<P>) -> WorkerEvent<P> {
    match signal {
        Signal::Report(Report::Candidate(candidate)) => {
            WorkerEvent::Candidate { worker, candidate }
        }
        Signal::Report(Report::Unknown(reason)) => WorkerEvent::Unknown { worker, reason },
        Signal::Report(Report::Failure(cause)) => WorkerEvent::Failure { worker, cause },
        Signal::Exited { panicked } => WorkerEvent::Exited { worker, panicked },
    }
}

/// Signals the end of a worker's thread, then stops the peer: what the peer reports once it
/// observes that stop follows this exit in the parent's order of events.
struct ExitGuard<'a, P: Payloads> {
    worker: WorkerId,
    signals: SyncSender<(WorkerId, Signal<P>)>,
    stops: &'a [InternalStop; 2],
}

impl<P: Payloads> Drop for ExitGuard<'_, P> {
    fn drop(&mut self) {
        let panicked = std::thread::panicking();
        let _ = self
            .signals
            .send((self.worker, Signal::Exited { panicked }));
        self.stops[self.worker.peer().index()].stop(StopCause::PeerExited);
    }
}

/// Worker unwinding payloads, retaining only one explicitly taken for the caller.
#[derive(Default)]
struct Panics([Option<Box<dyn Any + Send>>; 2]);

impl Drop for Panics {
    fn drop(&mut self) {
        for payload in self.0.iter_mut().filter_map(Option::take) {
            std::mem::forget(payload);
        }
    }
}

/// The parent's hold on both worker threads.
struct Workers<'scope, 'env> {
    stops: &'env [InternalStop; 2],
    /// A worker's wait after its report ends when its entry is dropped.
    waits: [Option<SyncSender<Infallible>>; 2],
    threads: [Option<ScopedJoinHandle<'scope, ()>>; 2],
}

impl Workers<'_, '_> {
    fn stop(&mut self, worker: WorkerId, cause: StopCause) {
        self.stops[worker.index()].stop(cause);
        self.release(worker);
    }

    fn release(&mut self, worker: WorkerId) {
        self.waits[worker.index()] = None;
    }

    /// Joins both threads and returns what each one that unwound panicked with.
    fn join(&mut self) -> Panics {
        Panics(WorkerId::BOTH.map(|worker| self.threads[worker.index()].take()?.join().err()))
    }
}

impl Drop for Workers<'_, '_> {
    /// Stops and joins the workers that still run: after a failed spawn, and when the parent
    /// unwinds. A worker that ended is past its stop.
    fn drop(&mut self) {
        for worker in WorkerId::BOTH {
            self.stop(worker, StopCause::CheckFailed);
        }
        self.join();
    }
}

/// Decides one check with two workers and returns after every started worker was joined.
///
/// Threads are spawned in [`WorkerId::BOTH`] order, each with `stacks` bytes, and each runs `work`
/// once, then stays after its report until the parent ends its wait. The parent validates candidates with
/// `validate` on the calling thread. `control` is the check's own: its stop is the only stop the
/// result reports, and each worker's control measures the same timeout from the same start.
/// Validation polls the check's control, returns at its stop, and never waits for a worker.
pub(crate) fn run_two_workers<P, W, V>(
    control: &CheckControl,
    stacks: [usize; 2],
    work: W,
    mut validate: V,
) -> Result<Outcome<P>, RunError>
where
    P: Payloads,
    P::Lemma: Send,
    P::Candidate: Send,
    P::Reason: Send,
    P::Cause: Send,
    W: Fn(Seat<'_, P::Lemma>) -> Report<P> + Sync,
    V: FnMut(WorkerId, P::Candidate) -> Validation<P::Checked, P::Reason, P::Cause>,
{
    let origin = control.origin().ok_or(RunError::TestClock)?;
    let stops = [InternalStop::default(), InternalStop::default()];
    std::thread::scope(|scope| {
        let (signals, received) = sync_channel::<(WorkerId, Signal<P>)>(SIGNALS);
        let mut workers = Workers {
            stops: &stops,
            waits: [None, None],
            threads: [None, None],
        };
        // A lemma goes from its worker straight into the peer's inbox: the parent takes no part.
        let (first_outbox, second_inbox) = sync_channel::<P::Lemma>(LEMMA_QUEUE);
        let (second_outbox, first_inbox) = sync_channel::<P::Lemma>(LEMMA_QUEUE);
        let exchange = [(first_outbox, first_inbox), (second_outbox, second_inbox)];
        for (worker, (outbox, inbox)) in WorkerId::BOTH.into_iter().zip(exchange) {
            let (leave, wait) = sync_channel::<Infallible>(0);
            let signals = signals.clone();
            let (origin, work, stops) = (&origin, &work, &stops);
            #[cfg(test)]
            let stack = tests::requested_stack(worker, stacks[worker.index()]);
            #[cfg(not(test))]
            let stack = stacks[worker.index()];
            let thread = Builder::new()
                .name(THREAD_NAMES[worker.index()].into())
                .stack_size(stack)
                .spawn_scoped(scope, move || {
                    let exit = ExitGuard {
                        worker,
                        signals,
                        stops,
                    };
                    let own = &stops[worker.index()];
                    let control = CheckControl::with_origin(origin, own.token.clone());
                    let report = work(Seat {
                        worker,
                        control: &control,
                        outbox,
                        inbox,
                        stop: own,
                    });
                    let _ = exit.signals.send((worker, Signal::Report(report)));
                    // The worker stays until the parent ends its wait: its exit stops the peer.
                    let _ = wait.recv();
                });
            let thread = match thread {
                Ok(thread) => thread,
                Err(error) => {
                    for started in WorkerId::BOTH {
                        workers.stop(started, StopCause::CheckFailed);
                    }
                    let mut panics = workers.join();
                    let failure = received
                        .try_iter()
                        .find_map(|(worker, signal)| match signal {
                            Signal::Report(Report::Failure(cause)) => {
                                Some(Failure::Worker { worker, cause })
                            }
                            Signal::Exited { panicked: true } => Some(Failure::Unwound(worker)),
                            _ => None,
                        });
                    let panic = match failure {
                        Some(Failure::Unwound(worker)) => panics.0[worker.index()].take(),
                        _ => None,
                    };
                    return match failure {
                        Some(failure) => Ok(Outcome::Vetoed { failure, panic }),
                        None => Err(RunError::Spawn { worker, error }),
                    };
                }
            };
            workers.threads[worker.index()] = Some(thread);
            workers.waits[worker.index()] = Some(leave);
        }

        let mut arbiter = Arbiter::<P>::new();
        let mut pending = VecDeque::new();
        let mut panics = Panics::default();
        loop {
            let signal = received.recv_timeout(PARENT_POLL);
            if let Err(reason) = control.poll() {
                pending.extend(arbiter.apply(WorkerEvent::StopObserved(reason)));
            }
            if let Ok((worker, signal)) = signal {
                pending.extend(arbiter.apply(event(worker, signal)));
            }
            while let Some(command) = pending.pop_front() {
                match command {
                    Command::Forward { .. } => unreachable!("the run offers the arbiter no lemma"),
                    Command::Validate { worker, candidate } => {
                        let outcome = validate(worker, candidate);
                        pending.extend(arbiter.apply(WorkerEvent::ValidationFinished(outcome)));
                    }
                    Command::Stop { worker, cause } => workers.stop(worker, cause),
                    Command::Release(worker) => workers.release(worker),
                    Command::Join => {
                        panics = workers.join();
                        // Both threads ended: the channel holds every signal they sent.
                        for (worker, signal) in received.try_iter() {
                            pending.extend(arbiter.apply(event(worker, signal)));
                        }
                        let [first, last] = WorkerId::BOTH;
                        pending.extend(arbiter.apply(WorkerEvent::Joined(first)));
                        // The check's own stop outranks a selected candidate until the last join.
                        if let Err(reason) = control.poll() {
                            pending.extend(arbiter.apply(WorkerEvent::StopObserved(reason)));
                        }
                        pending.extend(arbiter.apply(WorkerEvent::Joined(last)));
                    }
                    Command::Publish { worker, checked } => {
                        return Ok(Outcome::Published { worker, checked });
                    }
                    Command::Unknown(reasons) => return Ok(Outcome::Unknown(reasons)),
                    Command::Stopped(reason) => return Ok(Outcome::Stopped(reason)),
                    Command::Veto(failure) => {
                        let panic = match failure {
                            Failure::Unwound(worker) => panics.0[worker.index()].take(),
                            _ => None,
                        };
                        return Ok(Outcome::Vetoed { failure, panic });
                    }
                }
            }
        }
    })
}

#[cfg(test)]
pub(crate) use tests::cleanup_regressions::before_lemma_drain;
#[cfg(all(test, feature = "certify"))]
pub(crate) use tests::cleanup_regressions::with_second_stack;

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::collections::hash_map::DefaultHasher;
    use std::collections::HashSet;
    use std::hash::{BuildHasher, BuildHasherDefault};
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc::TrySendError;
    use std::sync::{Arc, Barrier, Mutex};
    use std::time::Instant;

    use super::super::base::tests::captures;
    use super::super::base::WorkerBase;
    use super::super::exchange::{ExchangeCounts, ImportCounts, LemmaExchange, SharedLemma};
    use super::*;
    use crate::certify::{TransientCertificateFailure, UnsatEvidenceLevel};
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::engine::encode::worker_check::solve_checked_from_base;
    use crate::engine::encode::{build_worker_base, solve_checked, EngineAnswer, EngineStats};
    use crate::engine::ir::AtomId;
    use crate::engine::symmetry::MemberOrder;
    use crate::query::{CheckLimits, QuerySnapshot};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    #[derive(Debug)]
    struct Plain;

    impl Payloads for Plain {
        type Lemma = u32;
        type Candidate = &'static str;
        type Checked = &'static str;
        type Reason = &'static str;
        type Cause = &'static str;
    }

    const STACKS: [usize; 2] = [8 << 20; 2];
    /// A stack no thread can get.
    const NO_STACK: usize = 1 << 62;
    /// How long a test worker keeps a wait that a correct run ends at once.
    const GIVE_UP: Duration = Duration::from_secs(10);
    /// Far longer than the parent takes to apply an event and perform its commands.
    const SETTLED: Duration = Duration::from_millis(100);

    thread_local! {
        static THREAD_END: RefCell<Option<ThreadEnd>> = const { RefCell::new(None) };
    }

    /// Counts the end of the thread it is left on. Its destructor runs when the thread's own
    /// storage is torn down: a join of the thread waits for that, the end of a scope does not.
    struct ThreadEnd(Arc<AtomicUsize>);

    impl Drop for ThreadEnd {
        fn drop(&mut self) {
            // Long enough that only a join of the thread can have waited for the count.
            std::thread::sleep(SETTLED / 5);
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    fn count_thread_end(ended: &Arc<AtomicUsize>) {
        THREAD_END.with(|slot| *slot.borrow_mut() = Some(ThreadEnd(Arc::clone(ended))));
    }

    /// What a worker saw when its control stopped it.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct Observed {
        reason: StopReason,
        cause: Option<StopCause>,
    }

    /// Polls the worker's control as a search with no time limit of its own does, until the
    /// control stops it.
    fn search<L>(seat: &Seat<'_, L>) -> Observed {
        let started = Instant::now();
        loop {
            if let Err(reason) = seat.control.poll() {
                let cause = seat.stop_cause();
                return Observed { reason, cause };
            }
            assert!(started.elapsed() < GIVE_UP, "no stop reached the worker");
            std::thread::yield_now();
        }
    }

    fn unlimited() -> CheckControl {
        CheckControl::new(&CheckLimits::default())
    }

    fn cancellable() -> (CheckControl, CancellationToken) {
        let token = CancellationToken::new();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        });
        (control, token)
    }

    fn accept(
        _: WorkerId,
        candidate: &'static str,
    ) -> Validation<&'static str, &'static str, &'static str> {
        Validation::Accepted(candidate)
    }

    #[test]
    fn unknown_of_one_worker_leaves_its_peer_searching_and_the_peers_answer_is_published() {
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => Report::Unknown("gave up"),
                WorkerId::Second => {
                    let started = Instant::now();
                    while started.elapsed() < SETTLED {
                        if seat.control.poll().is_err() || seat.stop_cause().is_some() {
                            return Report::Unknown("disturbed");
                        }
                        std::thread::yield_now();
                    }
                    Report::Candidate("second")
                }
            },
            accept,
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Published {
                    worker: WorkerId::Second,
                    checked: "second"
                })
            ),
            "{outcome:?}"
        );
    }

    #[test]
    fn two_unknowns_give_one_reasoned_unknown_after_both_workers_were_joined() {
        let ended = Arc::default();
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| {
                count_thread_end(&ended);
                let (name, reason) = match seat.worker {
                    WorkerId::First => ("axiom-worker-1", "first gave up"),
                    WorkerId::Second => ("axiom-worker-2", "second gave up"),
                };
                assert_eq!(std::thread::current().name(), Some(name));
                Report::Unknown(reason)
            },
            accept,
        );
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Unknown([
                    NoAnswer::Unknown("first gave up"),
                    NoAnswer::Unknown("second gave up")
                ]))
            ),
            "{outcome:?}"
        );
    }

    #[test]
    fn first_accepted_candidate_is_published_once_after_both_workers_were_joined() {
        let ended = Arc::default();
        let mut validated = Vec::new();
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| {
                count_thread_end(&ended);
                match seat.worker {
                    WorkerId::First => Report::Candidate("first"),
                    WorkerId::Second => {
                        search(&seat);
                        Report::Candidate("late")
                    }
                }
            },
            |worker, candidate| {
                validated.push((worker, candidate));
                Validation::Accepted(candidate)
            },
        );
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Published {
                    worker: WorkerId::First,
                    checked: "first"
                })
            ),
            "{outcome:?}"
        );
        assert_eq!(validated, [(WorkerId::First, "first")]);
    }

    #[test]
    fn loser_is_stopped_by_its_internal_flag_and_the_users_token_stays_unset() {
        let (control, token) = cancellable();
        let seen = Mutex::new(None);
        let outcome = run_two_workers::<Plain, _, _>(
            &control,
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => Report::Candidate("first"),
                WorkerId::Second => {
                    *seen.lock().unwrap() = Some(search(&seat));
                    Report::Unknown("stopped")
                }
            },
            accept,
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Published {
                    worker: WorkerId::First,
                    checked: "first"
                })
            ),
            "{outcome:?}"
        );
        // The winner's exit may stop the loser before the parent's own stop does.
        let seen = seen.into_inner().unwrap().unwrap();
        assert_eq!(seen.reason, StopReason::Cancelled);
        assert!(
            matches!(seen.cause, Some(StopCause::PeerWon | StopCause::PeerExited)),
            "{seen:?}"
        );
        assert!(!token.is_cancelled());
        assert_eq!(control.poll(), Ok(()));
    }

    #[test]
    fn candidate_without_a_verdict_leaves_the_peers_candidate_to_be_published() {
        let mut validated = Vec::new();
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => Report::Candidate("first"),
                WorkerId::Second => {
                    std::thread::sleep(SETTLED);
                    Report::Candidate("second")
                }
            },
            |worker, candidate| {
                validated.push(worker);
                match worker {
                    WorkerId::First => Validation::Incomplete("no verdict"),
                    WorkerId::Second => Validation::Accepted(candidate),
                }
            },
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Published {
                    worker: WorkerId::Second,
                    checked: "second"
                })
            ),
            "{outcome:?}"
        );
        assert_eq!(validated, WorkerId::BOTH);
    }

    fn message(panic: &(dyn Any + Send)) -> Option<&str> {
        panic
            .downcast_ref::<&str>()
            .copied()
            .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
    }

    #[test]
    fn worker_that_unwinds_stops_its_peer_and_the_failure_is_returned() {
        let ended = Arc::default();
        let seen = Mutex::new(None);
        let mut validations = 0;
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| {
                count_thread_end(&ended);
                match seat.worker {
                    WorkerId::First => panic!("first worker fault"),
                    WorkerId::Second => {
                        *seen.lock().unwrap() = Some(search(&seat));
                        Report::Unknown("stopped")
                    }
                }
            },
            |worker, candidate| {
                validations += 1;
                accept(worker, candidate)
            },
        );
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        let Ok(Outcome::Vetoed {
            failure: Failure::Unwound(WorkerId::First),
            panic: Some(panic),
        }) = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(message(&*panic), Some("first worker fault"));
        assert_eq!(validations, 0);
        // The parent's stop after the failure may come before the stop of the exit itself.
        let seen = seen.into_inner().unwrap().unwrap();
        assert_eq!(seen.reason, StopReason::Cancelled);
        assert!(
            matches!(
                seen.cause,
                Some(StopCause::PeerExited | StopCause::CheckFailed)
            ),
            "{seen:?}"
        );
    }

    #[test]
    fn failure_report_of_a_worker_stops_its_peer_and_is_returned() {
        let seen = Mutex::new(None);
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => {
                    *seen.lock().unwrap() = Some(search(&seat));
                    Report::Unknown("stopped")
                }
                WorkerId::Second => Report::Failure("certificate rejected"),
            },
            accept,
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Vetoed {
                    failure: Failure::Worker {
                        worker: WorkerId::Second,
                        cause: "certificate rejected"
                    },
                    panic: None
                })
            ),
            "{outcome:?}"
        );
        assert_eq!(
            seen.into_inner().unwrap(),
            Some(Observed {
                reason: StopReason::Cancelled,
                cause: Some(StopCause::CheckFailed)
            })
        );
    }

    #[test]
    fn exit_guard_signals_the_exit_before_it_stops_the_peer() {
        let (signals, received) = sync_channel::<(WorkerId, Signal<Plain>)>(0);
        let stops = [InternalStop::default(), InternalStop::default()];
        let [peer, own] = &stops;
        let (before, signal) = std::thread::scope(|scope| {
            scope.spawn(|| {
                let _exit = ExitGuard {
                    worker: WorkerId::Second,
                    signals,
                    stops: &stops,
                };
            });
            // Nobody took the signal yet, so the guard has not reached the peer's stop.
            std::thread::sleep(SETTLED);
            let before = (peer.flag.cause(), peer.token.is_cancelled());
            (before, received.recv())
        });
        assert_eq!(before, (None, false));
        assert!(matches!(
            signal,
            Ok((WorkerId::Second, Signal::Exited { panicked: false }))
        ));
        assert_eq!(peer.flag.cause(), Some(StopCause::PeerExited));
        assert!(peer.token.is_cancelled());
        assert_eq!(own.flag.cause(), None);
        assert!(!own.token.is_cancelled());
    }

    #[test]
    fn exit_guard_of_an_unwinding_thread_signals_the_unwinding() {
        let (signals, received) = sync_channel::<(WorkerId, Signal<Plain>)>(1);
        let stops = [InternalStop::default(), InternalStop::default()];
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            let _exit = ExitGuard {
                worker: WorkerId::First,
                signals,
                stops: &stops,
            };
            panic!("fault");
        }));
        assert!(unwound.is_err());
        assert!(matches!(
            received.try_recv(),
            Ok((WorkerId::First, Signal::Exited { panicked: true }))
        ));
        let [own, peer] = &stops;
        assert_eq!(peer.flag.cause(), Some(StopCause::PeerExited));
        assert_eq!(own.flag.cause(), None);
    }

    #[test]
    fn worker_that_unwinds_while_it_takes_a_lemma_stops_a_peer_without_a_time_limit() {
        let seen = Mutex::new(None);
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => {
                    let lemma = seat.inbox.recv_timeout(GIVE_UP).unwrap();
                    panic!("fault while taking lemma {lemma}");
                }
                WorkerId::Second => {
                    seat.outbox.try_send(7).unwrap();
                    *seen.lock().unwrap() = Some(search(&seat));
                    Report::Unknown("stopped")
                }
            },
            accept,
        );
        let Ok(Outcome::Vetoed {
            failure: Failure::Unwound(WorkerId::First),
            panic: Some(panic),
        }) = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(message(&*panic), Some("fault while taking lemma 7"));
        let seen = seen.into_inner().unwrap().unwrap();
        assert_eq!(seen.reason, StopReason::Cancelled);
        assert!(
            matches!(
                seen.cause,
                Some(StopCause::PeerExited | StopCause::CheckFailed)
            ),
            "{seen:?}"
        );
    }

    #[test]
    fn worker_that_unwinds_after_its_peer_was_selected_vetoes_the_publication() {
        let mut validated = Vec::new();
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => Report::Candidate("first"),
                WorkerId::Second => {
                    search(&seat);
                    panic!("loser fault");
                }
            },
            |worker, candidate| {
                validated.push(worker);
                accept(worker, candidate)
            },
        );
        let Ok(Outcome::Vetoed {
            failure: Failure::Unwound(WorkerId::Second),
            panic: Some(panic),
        }) = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(message(&*panic), Some("loser fault"));
        assert_eq!(validated, [WorkerId::First]);
    }

    #[test]
    fn failed_validation_of_the_parent_stops_both_workers() {
        let ended = Arc::default();
        let seen = Mutex::new(None);
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| {
                count_thread_end(&ended);
                match seat.worker {
                    WorkerId::First => {
                        *seen.lock().unwrap() = Some(search(&seat));
                        Report::Unknown("stopped")
                    }
                    WorkerId::Second => Report::Candidate("second"),
                }
            },
            |_, _| Validation::Failed("certifier fault"),
        );
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Vetoed {
                    failure: Failure::Validation {
                        worker: WorkerId::Second,
                        cause: "certifier fault"
                    },
                    panic: None
                })
            ),
            "{outcome:?}"
        );
        assert_eq!(
            seen.into_inner().unwrap(),
            Some(Observed {
                reason: StopReason::Cancelled,
                cause: Some(StopCause::CheckFailed)
            })
        );
    }

    #[test]
    fn validation_that_unwinds_stops_and_joins_both_workers_before_the_panic_leaves() {
        let control = unlimited();
        let ended = Arc::default();
        let seen = Mutex::new(None);
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            run_two_workers::<Plain, _, _>(
                &control,
                STACKS,
                |seat| {
                    count_thread_end(&ended);
                    match seat.worker {
                        WorkerId::First => {
                            *seen.lock().unwrap() = Some(search(&seat));
                            Report::Unknown("stopped")
                        }
                        WorkerId::Second => Report::Candidate("second"),
                    }
                },
                |_, _| panic!("certifier fault"),
            )
        }));
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        assert_eq!(message(&*unwound.unwrap_err()), Some("certifier fault"));
        assert_eq!(
            seen.into_inner().unwrap(),
            Some(Observed {
                reason: StopReason::Cancelled,
                cause: Some(StopCause::CheckFailed)
            })
        );
    }

    #[test]
    fn users_stop_before_publication_outranks_the_selected_candidate() {
        let (control, token) = cancellable();
        let mut validated = Vec::new();
        let outcome = run_two_workers::<Plain, _, _>(
            &control,
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => Report::Candidate("first"),
                WorkerId::Second => {
                    search(&seat);
                    Report::Unknown("stopped")
                }
            },
            |worker, candidate| {
                validated.push(worker);
                token.cancel();
                accept(worker, candidate)
            },
        );
        assert!(
            matches!(outcome, Ok(Outcome::Stopped(StopReason::Cancelled))),
            "{outcome:?}"
        );
        assert_eq!(validated, [WorkerId::First]);
    }

    #[test]
    fn users_stop_during_the_search_stops_both_workers_and_is_reported_as_the_users() {
        let (control, token) = cancellable();
        let seen = Mutex::new([None; 2]);
        let outcome = run_two_workers::<Plain, _, _>(
            &control,
            STACKS,
            |seat| {
                if seat.worker == WorkerId::First {
                    std::thread::sleep(SETTLED);
                    token.cancel();
                }
                seen.lock().unwrap()[seat.worker.index()] = Some(search(&seat));
                Report::Unknown("stopped")
            },
            accept,
        );
        assert!(
            matches!(outcome, Ok(Outcome::Stopped(StopReason::Cancelled))),
            "{outcome:?}"
        );
        // Only the parent hands the user's stop to a worker; the first worker's exit may then
        // stop the second before the parent's own stop does.
        let [first, second] = seen.into_inner().unwrap().map(Option::unwrap);
        assert_eq!(
            first,
            Observed {
                reason: StopReason::Cancelled,
                cause: Some(StopCause::ExternalStop)
            }
        );
        assert_eq!(second.reason, StopReason::Cancelled);
        assert!(
            matches!(
                second.cause,
                Some(StopCause::ExternalStop | StopCause::PeerExited)
            ),
            "{second:?}"
        );
    }

    #[test]
    fn one_original_deadline_governs_both_workers_and_the_parent() {
        // The parent must reach its wait below before the deadline: the second left of the limit
        // is far beyond starting two threads on a loaded machine.
        const LIMIT: Duration = Duration::from_secs(3);
        const HEAD_START: Duration = Duration::from_secs(2);
        for late in WorkerId::BOTH {
            let control = CheckControl::new(&CheckLimits {
                timeout: Some(LIMIT),
                ..CheckLimits::default()
            });
            // The check began before its workers start.
            std::thread::sleep(HEAD_START);
            let seen = Mutex::new(None);
            let outcome = run_two_workers::<Plain, _, _>(
                &control,
                STACKS,
                |seat| {
                    if seat.worker == late {
                        let started = Instant::now();
                        let observed = search(&seat);
                        *seen.lock().unwrap() = Some((observed, started.elapsed()));
                        Report::Unknown("stopped")
                    } else {
                        Report::Candidate("on time")
                    }
                },
                |worker, candidate| {
                    // The parent stays here, so only the late worker's own control can stop it.
                    let started = Instant::now();
                    while seen.lock().unwrap().is_none() || control.poll().is_ok() {
                        assert!(started.elapsed() < GIVE_UP, "the deadline stopped nobody");
                        std::thread::yield_now();
                    }
                    accept(worker, candidate)
                },
            );
            let (observed, ran) = seen.into_inner().unwrap().unwrap();
            assert_eq!(
                observed,
                Observed {
                    reason: StopReason::TimedOut,
                    cause: None
                }
            );
            // The late worker has what is left of the check's limit: a limit counted from its own
            // start would let it run three times as long.
            assert!(ran < (LIMIT - HEAD_START) * 2, "{ran:?}");
            assert!(
                matches!(outcome, Ok(Outcome::Stopped(StopReason::TimedOut))),
                "{outcome:?}"
            );
        }
    }

    #[derive(Debug)]
    struct Counted;

    impl Payloads for Counted {
        type Lemma = Arc<()>;
        type Candidate = Arc<()>;
        type Checked = Arc<()>;
        type Reason = &'static str;
        type Cause = &'static str;
    }

    #[test]
    fn nothing_of_the_workers_is_left_after_the_run() {
        let probe = Arc::new(());
        let ended = Arc::default();
        let queued = AtomicUsize::new(usize::MAX);
        let outcome = run_two_workers::<Counted, _, _>(
            &unlimited(),
            STACKS,
            |seat| {
                count_thread_end(&ended);
                for _ in 0..LEMMA_QUEUE {
                    seat.outbox.try_send(Arc::clone(&probe)).unwrap();
                }
                // The peer's inbox holds these lemmas; its worker takes none of them.
                std::thread::sleep(SETTLED);
                for _ in 0..LEMMA_QUEUE {
                    let _ = seat.outbox.try_send(Arc::clone(&probe));
                }
                queued.fetch_min(Arc::strong_count(&probe) - 1, Ordering::SeqCst);
                Report::Candidate(Arc::clone(&probe))
            },
            |_, candidate| Validation::Accepted(candidate),
        );
        assert_eq!(ended.load(Ordering::SeqCst), 2);
        assert!(queued.load(Ordering::SeqCst) >= LEMMA_QUEUE);
        let Ok(Outcome::Published { checked, .. }) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(Arc::strong_count(&probe), 2);
        drop(checked);
        assert_eq!(Arc::strong_count(&probe), 1);
    }

    #[test]
    fn worker_that_cannot_start_ends_the_run_after_a_started_peer_was_stopped_and_joined() {
        for failing in WorkerId::BOTH {
            let ended = Arc::default();
            let seen = Mutex::new(None);
            let mut stacks = STACKS;
            stacks[failing.index()] = NO_STACK;
            let outcome = run_two_workers::<Plain, _, _>(
                &unlimited(),
                stacks,
                |seat| {
                    count_thread_end(&ended);
                    *seen.lock().unwrap() = Some(search(&seat));
                    Report::Unknown("stopped")
                },
                accept,
            );
            assert!(
                matches!(outcome, Err(RunError::Spawn { worker, .. }) if worker == failing),
                "{outcome:?}"
            );
            let started = failing == WorkerId::Second;
            assert_eq!(ended.load(Ordering::SeqCst), usize::from(started));
            assert_eq!(
                seen.into_inner().unwrap(),
                started.then_some(Observed {
                    reason: StopReason::Cancelled,
                    cause: Some(StopCause::CheckFailed)
                })
            );
        }
    }

    #[test]
    fn check_on_a_test_clock_starts_no_worker() {
        let control = CheckControl::with_test_clock(&CheckLimits::default(), || Duration::ZERO);
        let started = AtomicUsize::new(0);
        let outcome = run_two_workers::<Plain, _, _>(
            &control,
            STACKS,
            |_| {
                started.fetch_add(1, Ordering::SeqCst);
                Report::Unknown("started")
            },
            accept,
        );
        assert!(matches!(outcome, Err(RunError::TestClock)), "{outcome:?}");
        assert_eq!(started.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn lemmas_of_a_worker_reach_its_peer_in_order_and_never_the_worker_itself() {
        let taken = Mutex::new(Vec::new());
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => {
                    for lemma in [3, 1, 2] {
                        seat.outbox.try_send(lemma).unwrap();
                    }
                    let started = Instant::now();
                    while taken.lock().unwrap().len() < 3 {
                        assert!(started.elapsed() < GIVE_UP, "the peer took no lemma");
                        std::thread::yield_now();
                    }
                    match seat.inbox.try_recv() {
                        Ok(_) => Report::Unknown("took its own lemma"),
                        Err(_) => Report::Unknown("offered"),
                    }
                }
                WorkerId::Second => {
                    for _ in 0..3 {
                        let lemma = seat.inbox.recv_timeout(GIVE_UP).unwrap();
                        taken.lock().unwrap().push(lemma);
                    }
                    Report::Unknown("took")
                }
            },
            accept,
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Unknown([
                    NoAnswer::Unknown("offered"),
                    NoAnswer::Unknown("took")
                ]))
            ),
            "{outcome:?}"
        );
        assert_eq!(taken.into_inner().unwrap(), [3, 1, 2]);
    }

    #[test]
    fn full_inbox_refuses_a_lemma_and_the_inbox_of_a_worker_past_its_search_is_closed() {
        let accepted = AtomicUsize::new(0);
        let refused = Mutex::new(None);
        let outcome = run_two_workers::<Plain, _, _>(
            &unlimited(),
            STACKS,
            |seat| match seat.worker {
                WorkerId::First => {
                    // The peer takes nothing: its inbox fills.
                    let full = loop {
                        match seat.outbox.try_send(0) {
                            Ok(()) => accepted.fetch_add(1, Ordering::SeqCst),
                            Err(refusal) => break matches!(refusal, TrySendError::Full(_)),
                        };
                    };
                    *refused.lock().unwrap() = Some(full);
                    // The peer ends its search now and drops its inbox.
                    let started = Instant::now();
                    while !matches!(seat.outbox.try_send(0), Err(TrySendError::Disconnected(_))) {
                        if started.elapsed() > GIVE_UP {
                            return Report::Unknown("the inbox stayed open");
                        }
                        std::thread::yield_now();
                    }
                    Report::Unknown("the inbox closed")
                }
                WorkerId::Second => {
                    let started = Instant::now();
                    while refused.lock().unwrap().is_none() {
                        assert!(started.elapsed() < GIVE_UP, "the inbox refused no lemma");
                        std::thread::yield_now();
                    }
                    Report::Unknown("took nothing")
                }
            },
            accept,
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Unknown([
                    NoAnswer::Unknown("the inbox closed"),
                    NoAnswer::Unknown("took nothing")
                ]))
            ),
            "{outcome:?}"
        );
        assert_eq!(accepted.load(Ordering::SeqCst), LEMMA_QUEUE);
        assert_eq!(refused.into_inner().unwrap(), Some(true));
    }

    type CheckedAnswer = (
        EngineAnswer<TransientCertificateFailure>,
        Option<UnsatEvidenceLevel>,
    );

    /// The payloads of two checked workers of one base.
    #[derive(Debug)]
    struct CheckedWorkers;

    impl Payloads for CheckedWorkers {
        type Lemma = SharedLemma;
        type Candidate = CheckedAnswer;
        /// The reconstructed values of a SAT answer, or `None` for an UNSAT answer.
        type Checked = Option<Vec<u32>>;
        type Reason = StopReason;
        type Cause = &'static str;
    }

    /// Validates an answer as the tests of a checked worker run do: a SAT answer by its
    /// reconstruction and original assertions, an UNSAT answer by its `Lemma` evidence and ledger.
    fn validate_answer(
        snapshot: &QuerySnapshot,
        answer: CheckedAnswer,
    ) -> Validation<Option<Vec<u32>>, StopReason, &'static str> {
        match answer {
            (EngineAnswer::Sat(mut candidate), None) => match candidate.reconstruct(snapshot) {
                Ok(()) => {
                    let values = candidate.into_parts().0;
                    let control = unlimited();
                    let checked = crate::model::complete_term_values(snapshot, &values, &control)
                        .ok()
                        .and_then(|completed| {
                            crate::certify::qf_uf::check_qf_uf(snapshot, completed, &control).ok()
                        });
                    match checked {
                        Some(crate::certify::qf_uf::Certification::Certified(_)) => {
                            Validation::Accepted(Some(values))
                        }
                        _ => Validation::Rejected("original assertions"),
                    }
                }
                Err(_) => Validation::Rejected("reconstruction"),
            },
            (EngineAnswer::Unsat(artifacts), Some(UnsatEvidenceLevel::Lemma)) => {
                match artifacts.validate_for(snapshot) {
                    Ok(()) => Validation::Accepted(None),
                    Err(_) => Validation::Rejected("ledger"),
                }
            }
            _ => Validation::Rejected("evidence"),
        }
    }

    fn report(answer: CheckedAnswer) -> Report<CheckedWorkers> {
        match answer {
            (EngineAnswer::Stopped(reason), _) => Report::Unknown(reason),
            answer @ (EngineAnswer::Sat(_) | EngineAnswer::Unsat(_), _) => {
                Report::Candidate(answer)
            }
            _ => Report::Failure("the worker's run failed"),
        }
    }

    /// The answer of a worker of the base that searches with `exchange`, its statistics and its
    /// exchange afterwards.
    fn searched(
        base: &WorkerBase,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        mut exchange: LemmaExchange,
    ) -> (CheckedAnswer, EngineStats, LemmaExchange) {
        let mut stats = EngineStats::default();
        let answer =
            solve_checked_from_base(base, snapshot, control, &mut stats, &mut exchange).unwrap();
        (answer, stats, exchange)
    }

    /// What a worker of the base that runs alone in `order` gives.
    struct Alone {
        answer: Validation<Option<Vec<u32>>, StopReason, &'static str>,
        restrictions: u64,
        /// The lemmas the worker exports, in the order it finds them.
        lemmas: Vec<SharedLemma>,
        counts: ExchangeCounts,
    }

    fn alone(
        base: &WorkerBase,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        order: MemberOrder,
    ) -> Alone {
        let (outbox, sent) = sync_channel(1 << 12);
        let exchange = LemmaExchange::exporting(base, outbox).with_member_order(order);
        let (answer, stats, exchange) = searched(base, snapshot, control, exchange);
        let counts = exchange.counts();
        drop(exchange);
        Alone {
            answer: validate_answer(snapshot, answer),
            restrictions: stats.symmetry_clauses,
            lemmas: sent.try_iter().collect(),
            counts,
        }
    }

    /// An inbox that holds a copy of each of the lemmas and takes no more.
    fn preloaded(lemmas: &[SharedLemma]) -> Receiver<SharedLemma> {
        let (outbox, inbox) = sync_channel(lemmas.len().max(1));
        for lemma in lemmas {
            let copy = SharedLemma::new(lemma.clause().into(), lemma.witness()).unwrap();
            outbox.try_send(copy).unwrap();
        }
        inbox
    }

    const DECLARATIONS: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const c U)(declare-fun f (U) U)(declare-const p Bool)(declare-const q Bool)";

    #[test]
    fn checked_workers_that_take_lemmas_as_they_search_publish_the_fresh_answer() {
        let mut statuses = Vec::new();
        for script in [
            "(assert (or (= a b) (= a c)))(assert (not (= (f a) (f b))))\
             (assert (not (= (f a) (f c))))(check-sat)",
            "(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))(check-sat)",
            "(assert (distinct (f a) (f b) (f c)))(assert (or (= a b) (= b c)))(check-sat)",
            "(assert (or p q))(check-sat-assuming ((not p) q))",
        ] {
            let (snapshot, control) = captures(&format!("{DECLARATIONS}{script}")).remove(0);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let fresh = validate_answer(
                &snapshot,
                solve_checked(&snapshot, &control, &mut EngineStats::default()),
            );
            let snapshots = Arc::strong_count(&snapshot);
            let traffic = Mutex::new([None; 2]);
            let outcome = run_two_workers::<CheckedWorkers, _, _>(
                &control,
                STACKS,
                |seat| {
                    let exchange =
                        LemmaExchange::exporting(&base, seat.outbox).with_inbox(seat.inbox);
                    let (answer, _, exchange) = searched(&base, &snapshot, seat.control, exchange);
                    traffic.lock().unwrap()[seat.worker.index()] =
                        Some((exchange.counts(), exchange.imports()));
                    report(answer)
                },
                |_, answer| validate_answer(&snapshot, answer),
            );
            let Ok(Outcome::Published { checked, .. }) = outcome else {
                panic!("{script}: {outcome:?}");
            };
            assert_eq!(Validation::Accepted(checked.clone()), fresh, "{script}");
            // Which lemmas cross depends on the race: each worker judged no more than its peer
            // had sent, and every lemma named atoms of its own.
            let traffic = traffic.into_inner().unwrap().map(Option::unwrap);
            for (worker, peer) in [(0, 1), (1, 0)] {
                let (imports, sent) = (traffic[worker].1, traffic[peer].0.sent);
                assert_eq!(imports.foreign, 0, "{script}");
                assert!(imports.imported + imports.refused <= sent, "{script}");
            }
            drop(checked);
            assert_eq!(Arc::strong_count(&snapshot), snapshots, "{script}");
            assert_eq!(Arc::strong_count(&base), 1, "{script}");
            statuses.push(fresh == Validation::Accepted(None));
        }
        assert!(statuses.contains(&true) && statuses.contains(&false));
    }

    /// `pigeons` constants that each equal one of `holes` interchangeable constants and, when
    /// `apart`, take pairwise different ones: more pigeons than holes are refuted by theory
    /// conflicts under every restriction of the holes' orbit.
    fn nests(pigeons: usize, holes: usize, apart: bool) -> String {
        let mut script = String::from("(declare-sort U 0)(declare-fun g (U) U)");
        for hole in 0..holes {
            script += &format!("(declare-const h{hole} U)");
        }
        for pigeon in 0..pigeons {
            script += &format!("(declare-const x{pigeon} U)(assert (or");
            for hole in 0..holes {
                script += &format!(" (= x{pigeon} h{hole})");
            }
            script += "))";
            for other in 0..pigeon {
                if apart {
                    script += &format!("(assert (not (= (g x{other}) (g x{pigeon}))))");
                }
            }
        }
        script + "(check-sat)"
    }

    const ORDERS: [MemberOrder; 2] = [MemberOrder::Ascending, MemberOrder::Descending];

    #[test]
    fn lemma_found_under_one_member_order_is_accepted_under_the_other() {
        for (pigeons, holes) in [(4, 3), (5, 4)] {
            let (snapshot, control) = captures(&nests(pigeons, holes, true)).remove(0);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let fresh = validate_answer(
                &snapshot,
                solve_checked(&snapshot, &control, &mut EngineStats::default()),
            );
            assert_eq!(fresh, Validation::Accepted(None));
            let found = ORDERS.map(|order| alone(&base, &snapshot, &control, order));
            for alone in &found {
                assert_eq!(alone.answer, fresh);
                assert!(alone.restrictions > 0);
                assert!(!alone.lemmas.is_empty());
                assert_eq!(alone.counts.full, 0);
            }
            // The two workers search under different restrictions and find different lemmas.
            let [ascending, descending] = &found;
            assert!(ascending
                .lemmas
                .iter()
                .any(|lemma| !descending.lemmas.contains(lemma)));
            assert!(descending
                .lemmas
                .iter()
                .any(|lemma| !ascending.lemmas.contains(lemma)));
            for (finder, taker) in [(0, 1), (1, 0)] {
                let lemmas = &found[finder].lemmas;
                let exchange = LemmaExchange::over(&base)
                    .with_inbox(preloaded(lemmas))
                    .with_member_order(ORDERS[taker]);
                let (answer, stats, exchange) = searched(&base, &snapshot, &control, exchange);
                assert_eq!(
                    exchange.imports(),
                    ImportCounts {
                        imported: lemmas.len() as u64,
                        refused: 0,
                        foreign: 0
                    }
                );
                assert_eq!(stats.symmetry_clauses, found[taker].restrictions);
                assert_eq!(validate_answer(&snapshot, answer), fresh);
            }
        }
    }

    #[test]
    fn member_order_of_a_worker_decides_which_member_its_restriction_takes() {
        let (snapshot, control) = captures(&nests(3, 3, true)).remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let fresh = validate_answer(
            &snapshot,
            solve_checked(&snapshot, &control, &mut EngineStats::default()),
        );
        let [ascending, descending] = ORDERS.map(|order| alone(&base, &snapshot, &control, order));
        // A check that has no peer restricts its orbits in ascending order.
        assert!(matches!(fresh, Validation::Accepted(Some(_))));
        assert_eq!(ascending.answer, fresh);
        // The first pigeon takes the first hole in one order and the last hole in the other.
        assert!(matches!(descending.answer, Validation::Accepted(Some(_))));
        assert_ne!(descending.answer, fresh);
        assert_eq!(ascending.restrictions, descending.restrictions);
        assert!(ascending.restrictions > 0);
    }

    #[test]
    fn restriction_of_an_orbit_is_not_exported_to_the_peer() {
        // The holes are interchangeable and no two pigeons are kept apart: each order restricts
        // the orbit, and no theory conflict occurs.
        let (snapshot, control) = captures(&nests(3, 3, false)).remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        for order in ORDERS {
            let alone = alone(&base, &snapshot, &control, order);
            assert!(matches!(alone.answer, Validation::Accepted(Some(_))));
            assert!(alone.restrictions > 0);
            assert_eq!(alone.lemmas, []);
            assert_eq!(alone.counts, ExchangeCounts::default());
        }
    }

    #[test]
    fn worker_that_decides_true_first_reaches_another_model() {
        let (snapshot, control) = captures(&format!(
            "{DECLARATIONS}(assert (or p q))(assert (or (= a b) (= a c)))(check-sat)"
        ))
        .remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let fresh = validate_answer(
            &snapshot,
            solve_checked(&snapshot, &control, &mut EngineStats::default()),
        );
        assert!(matches!(fresh, Validation::Accepted(Some(_))));
        let model = |exchange| {
            let (answer, stats, _) = searched(&base, &snapshot, &control, exchange);
            assert!(stats.sat.decisions > 0);
            validate_answer(&snapshot, answer)
        };
        assert_eq!(model(LemmaExchange::over(&base)), fresh);
        let other = model(LemmaExchange::over(&base).deciding_true_first());
        assert!(matches!(other, Validation::Accepted(Some(_))));
        assert_ne!(other, fresh);
    }

    #[test]
    fn two_checked_workers_of_different_orders_import_each_others_lemmas() {
        let (snapshot, control) = captures(&nests(5, 4, true)).remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let fresh = validate_answer(
            &snapshot,
            solve_checked(&snapshot, &control, &mut EngineStats::default()),
        );
        let exchange_of = |worker: WorkerId, outbox| {
            let exchange =
                LemmaExchange::exporting(&base, outbox).with_member_order(ORDERS[worker.index()]);
            match worker {
                WorkerId::First => exchange,
                WorkerId::Second => exchange.deciding_true_first(),
            }
        };
        let searched_alone = Barrier::new(2);
        let finished = AtomicUsize::new(0);
        let traffic = Mutex::new([None; 2]);
        let outcome = run_two_workers::<CheckedWorkers, _, _>(
            &control,
            STACKS,
            |seat| {
                // Each worker first searches alone: the lemmas it finds wait in its peer's inbox.
                let exporter = exchange_of(seat.worker, seat.outbox.clone());
                let (_, _, exporter) = searched(&base, &snapshot, seat.control, exporter);
                searched_alone.wait();
                // Then each searches again and takes those lemmas before its first slice, when
                // this search has found no lemma of its own.
                let exchange = exchange_of(seat.worker, seat.outbox).with_inbox(seat.inbox);
                let (answer, _, exchange) = searched(&base, &snapshot, seat.control, exchange);
                traffic.lock().unwrap()[seat.worker.index()] =
                    Some((exporter.counts().sent, exchange.imports()));
                finished.fetch_add(1, Ordering::SeqCst);
                report(answer)
            },
            |_, answer| {
                // No worker is stopped before both searched to their end.
                let started = Instant::now();
                while finished.load(Ordering::SeqCst) < 2 {
                    assert!(started.elapsed() < GIVE_UP, "a worker did not finish");
                    std::thread::yield_now();
                }
                validate_answer(&snapshot, answer)
            },
        );
        let Ok(Outcome::Published { checked, .. }) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(Validation::Accepted(checked), fresh);
        let traffic = traffic.into_inner().unwrap().map(Option::unwrap);
        for (worker, peer) in [(0, 1), (1, 0)] {
            let (imports, waiting) = (traffic[worker].1, traffic[peer].0);
            // The peer's search alone filled the inbox.
            assert_eq!(waiting, LEMMA_QUEUE as u64);
            assert!(imports.imported >= waiting, "{imports:?} {waiting}");
            assert_eq!((imports.refused, imports.foreign), (0, 0));
        }
    }

    /// A Boolean pigeonhole query: unsatisfiable, and searched for far longer than a test runs.
    fn pigeonhole(holes: usize) -> String {
        let mut script = String::new();
        for pigeon in 0..=holes {
            for hole in 0..holes {
                script += &format!("(declare-const p{pigeon}_{hole} Bool)");
            }
        }
        for pigeon in 0..=holes {
            script += "(assert (or";
            for hole in 0..holes {
                script += &format!(" p{pigeon}_{hole}");
            }
            script += "))";
        }
        for hole in 0..holes {
            for pigeon in 0..=holes {
                for other in pigeon + 1..=holes {
                    script +=
                        &format!("(assert (or (not p{pigeon}_{hole}) (not p{other}_{hole})))");
                }
            }
        }
        script + "(check-sat)"
    }

    #[test]
    fn internal_stop_ends_a_checked_search_that_has_no_time_limit() {
        let (snapshot, control) = captures(&format!(
            "{DECLARATIONS}(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)"
        ))
        .remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        // The loser searches a query of its own: two workers of one base search alike.
        let (long_snapshot, long_control) = captures(&pigeonhole(11)).remove(0);
        let long_base = build_worker_base(long_snapshot.clone(), &long_control).unwrap();
        let seen = Mutex::new(None);
        let outcome = run_two_workers::<CheckedWorkers, _, _>(
            &control,
            STACKS,
            |seat| {
                let mut exchange = LemmaExchange::default();
                let mut stats = EngineStats::default();
                match seat.worker {
                    WorkerId::First => {
                        std::thread::sleep(3 * SETTLED);
                        report(
                            solve_checked_from_base(
                                &base,
                                &snapshot,
                                seat.control,
                                &mut stats,
                                &mut exchange,
                            )
                            .unwrap(),
                        )
                    }
                    WorkerId::Second => {
                        let answer = solve_checked_from_base(
                            &long_base,
                            &long_snapshot,
                            seat.control,
                            &mut stats,
                            &mut exchange,
                        )
                        .unwrap();
                        let stopped =
                            matches!(answer, (EngineAnswer::Stopped(StopReason::Cancelled), None));
                        *seen.lock().unwrap() =
                            Some((stopped, seat.stop_cause(), stats.sat.conflicts));
                        report(answer)
                    }
                }
            },
            |_, answer| validate_answer(&snapshot, answer),
        );
        assert!(
            matches!(
                outcome,
                Ok(Outcome::Published {
                    worker: WorkerId::First,
                    checked: None
                })
            ),
            "{outcome:?}"
        );
        let (stopped, cause, conflicts) = seen.into_inner().unwrap().unwrap();
        assert!(stopped);
        assert!(
            matches!(cause, Some(StopCause::PeerWon | StopCause::PeerExited)),
            "{cause:?}"
        );
        assert!(conflicts > 0);
    }

    /// The snapshot of the first check of an SMT-LIB file.
    fn first_check(path: &str) -> Arc<QuerySnapshot> {
        let mut session = Session::new();
        let mut reader = SExprReader::new(path);
        reader.feed(&std::fs::read(path).unwrap()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                return Arc::new(prepared.into_ready().unwrap().0);
            }
        }
        panic!("the input has no check");
    }

    fn verdict(validation: &Validation<Option<Vec<u32>>, StopReason, &'static str>) -> String {
        match validation {
            Validation::Accepted(Some(_)) => "sat".into(),
            Validation::Accepted(None) => "unsat".into(),
            Validation::Incomplete(reason) => format!("incomplete-{reason:?}"),
            Validation::Rejected(cause) | Validation::Failed(cause) => format!("rejected-{cause}"),
        }
    }

    /// The exchange of a worker of a measured pair: the second worker restricts its orbits in
    /// descending order, and decides true first unless `ORDER_ONLY`.
    fn differing<const ORDER_ONLY: bool>(
        worker: WorkerId,
        exchange: LemmaExchange,
    ) -> LemmaExchange {
        match worker {
            WorkerId::First => exchange,
            WorkerId::Second if ORDER_ONLY => exchange.with_member_order(MemberOrder::Descending),
            WorkerId::Second => exchange
                .with_member_order(MemberOrder::Descending)
                .deciding_true_first(),
        }
    }

    /// The literals of a lemma in an order that does not depend on the worker that found it.
    fn literals(lemma: &SharedLemma) -> Vec<(AtomId, bool)> {
        let mut literals: Vec<_> = lemma
            .clause()
            .iter()
            .map(|literal| (literal.atom, literal.negated))
            .collect();
        literals.sort_by_cached_key(|literal| {
            BuildHasherDefault::<DefaultHasher>::default().hash_one(literal)
        });
        literals
    }

    /// The outcome of a search in the word of a row.
    fn answered(snapshot: &QuerySnapshot, answer: CheckedAnswer) -> String {
        match answer {
            (EngineAnswer::Stopped(reason), _) => format!("stopped-{reason:?}"),
            answer => verdict(&validate_answer(snapshot, answer)),
        }
    }

    /// One check of an SMT-LIB input, timed from the start of the check to its outcome, in one
    /// row. `PAIR_ARM` selects the run. Timed: `one` is the fresh checked solve; `lone` is the
    /// worker base and the first worker with no peer; `silent`, `sharing` and `wide` are two
    /// differing workers under the scoped run, without the exchange, with it, and with it
    /// through queues of `PAIR_QUEUE` lemmas. Not timed: `same` compares the first worker's
    /// search with the fresh solve's; `searches` compares the first worker, the second in
    /// descending order only and the second in full, each alone; `crossed` gives each worker
    /// every lemma its peer sent alone.
    #[test]
    #[ignore = "timing; ENCODING_INPUT names one SMT-LIB file, PAIR_ARM the run, PAIR_SECONDS the bound"]
    fn check_of_a_corpus_input_by_one_worker_or_two() {
        let path = std::env::var("ENCODING_INPUT").unwrap();
        let arm = std::env::var("PAIR_ARM").unwrap();
        let seconds: u64 = std::env::var("PAIR_SECONDS").map_or(20, |text| text.parse().unwrap());
        let snapshot = first_check(&path);
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            ..CheckLimits::default()
        };
        let work = |stats: &EngineStats| {
            (
                stats.sat.decisions,
                stats.sat.conflicts,
                stats.sat.theory_conflicts,
            )
        };
        let started = Instant::now();
        let control = CheckControl::new(&limits);
        let row = |fields: String| {
            println!(
                "PAIR_ROW\tarm={arm}\tseconds={:.3}\t{fields}",
                started.elapsed().as_secs_f64()
            );
        };
        if arm == "one" || arm == "same" {
            let mut stats = EngineStats::default();
            let answer = answered(&snapshot, solve_checked(&snapshot, &control, &mut stats));
            if arm == "one" {
                return row(format!(
                    "answer={answer}\tconflicts={}\tdecisions={}",
                    stats.sat.conflicts, stats.sat.decisions
                ));
            }
            let control = CheckControl::new(&limits);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let (outbox, _sent) = sync_channel(1 << 18);
            let exchange = LemmaExchange::exporting(&base, outbox);
            let (from_base, worker, _) = searched(&base, &snapshot, &control, exchange);
            let from_base = answered(&snapshot, from_base);
            return row(format!(
                "answer={answer}\tfrom_base={from_base}\tsame={}\tfresh={:?}\tworker={:?}",
                answer == from_base && work(&stats) == work(&worker),
                work(&stats),
                work(&worker),
            ));
        }
        let base = match build_worker_base(snapshot.clone(), &control) {
            Ok(base) => base,
            Err(error) => return row(format!("answer=no-base-{error:?}")),
        };
        let based = started.elapsed().as_secs_f64();
        if arm == "lone" {
            // The first worker of a pair without its peer: its first lemma finds the queue
            // closed and ends its export.
            let (outbox, inbox) = sync_channel(LEMMA_QUEUE);
            drop(inbox);
            let exchange = LemmaExchange::exporting(&base, outbox);
            let (answer, stats, _) = searched(&base, &snapshot, &control, exchange);
            let answer = answered(&snapshot, answer);
            return row(format!(
                "answer={answer}\tbase={based:.3}\tconflicts={}\tdecisions={}",
                stats.sat.conflicts, stats.sat.decisions
            ));
        }
        if arm == "searches" {
            let run = |exchange: fn(LemmaExchange) -> LemmaExchange| {
                let (outbox, sent) = sync_channel(1 << 18);
                let control = CheckControl::new(&limits);
                let (answer, stats, exchange) = searched(
                    &base,
                    &snapshot,
                    &control,
                    exchange(LemmaExchange::exporting(&base, outbox)),
                );
                assert_eq!(exchange.counts().full, 0);
                drop(exchange);
                let lemmas: Vec<_> = sent.try_iter().map(|lemma| literals(&lemma)).collect();
                (answered(&snapshot, answer), stats, lemmas)
            };
            let runs = [
                run(|exchange| exchange),
                run(|exchange| differing::<true>(WorkerId::Second, exchange)),
                run(|exchange| differing::<false>(WorkerId::Second, exchange)),
            ];
            let search = |index: usize| (work(&runs[index].1), &runs[index].2);
            let own: HashSet<_> = runs[0].2.iter().collect();
            let fresh = |index: usize| {
                runs[index]
                    .2
                    .iter()
                    .filter(|lemma| !own.contains(lemma))
                    .count()
            };
            let mut fields = format!(
                "restrictions={}\torder_differs={}\tfull_differs={}\torder_new={}\tfull_new={}",
                runs[0].1.symmetry_clauses,
                search(0) != search(1),
                search(0) != search(2),
                fresh(1),
                fresh(2),
            );
            for (name, (answer, stats, lemmas)) in ["first", "order", "full"].iter().zip(&runs) {
                fields += &format!(
                    "\t{name}={answer},{},{},{}",
                    stats.sat.decisions,
                    stats.sat.conflicts,
                    lemmas.len()
                );
            }
            return row(fields);
        }
        if arm == "crossed" {
            let alone = |worker: WorkerId| {
                let (outbox, sent) = sync_channel(1 << 18);
                let control = CheckControl::new(&limits);
                let exchange = differing::<false>(worker, LemmaExchange::exporting(&base, outbox));
                let (answer, _, exchange) = searched(&base, &snapshot, &control, exchange);
                assert_eq!(exchange.counts().full, 0);
                drop(exchange);
                let lemmas: Vec<_> = sent.try_iter().collect();
                (answered(&snapshot, answer), lemmas)
            };
            let taking = |worker: WorkerId, lemmas: &[SharedLemma]| {
                let (outbox, _sent) = sync_channel(1 << 18);
                let control = CheckControl::new(&limits);
                let exchange =
                    LemmaExchange::exporting(&base, outbox).with_inbox(preloaded(lemmas));
                let exchange = differing::<false>(worker, exchange);
                let (answer, stats, exchange) = searched(&base, &snapshot, &control, exchange);
                let imports = exchange.imports();
                format!(
                    "{},{},{},{},{}",
                    answered(&snapshot, answer),
                    imports.imported,
                    imports.refused,
                    imports.foreign,
                    stats.sat.conflicts
                )
            };
            let (first, second) = (alone(WorkerId::First), alone(WorkerId::Second));
            return row(format!(
                "first={},{}\tsecond={},{}\tfirst_taking={}\tsecond_taking={}",
                first.0,
                first.1.len(),
                second.0,
                second.1.len(),
                taking(WorkerId::First, &second.1),
                taking(WorkerId::Second, &first.1),
            ));
        }
        let sharing = match arm.as_str() {
            "sharing" | "wide" => true,
            "silent" => false,
            _ => panic!("unknown arm {arm}"),
        };
        // The wide arm passes the lemmas through queues of its own, in place of the run's.
        let wide = Mutex::new((arm == "wide").then(|| {
            let length: usize = std::env::var("PAIR_QUEUE").unwrap().parse().unwrap();
            let (first_outbox, second_inbox) = sync_channel(length);
            let (second_outbox, first_inbox) = sync_channel(length);
            [
                Some((first_outbox, first_inbox)),
                Some((second_outbox, second_inbox)),
            ]
        }));
        let traffic = Mutex::new([None; 2]);
        let validated = Mutex::new(None);
        let outcome = run_two_workers::<CheckedWorkers, _, _>(
            &control,
            [256 << 20; 2],
            |seat| {
                let (outbox, inbox) = match wide.lock().unwrap().as_mut() {
                    Some(ends) => ends[seat.worker.index()].take().unwrap(),
                    None => (seat.outbox, seat.inbox),
                };
                let exchange = LemmaExchange::exporting(&base, outbox);
                // A worker that takes no lemma closes its inbox: its peer's first lemma finds
                // the inbox closed and ends the peer's export.
                let exchange = if sharing {
                    exchange.with_inbox(inbox)
                } else {
                    drop(inbox);
                    exchange
                };
                let begun = Instant::now();
                let (answer, stats, exchange) = searched(
                    &base,
                    &snapshot,
                    seat.control,
                    differing::<false>(seat.worker, exchange),
                );
                traffic.lock().unwrap()[seat.worker.index()] = Some((
                    begun.elapsed().as_secs_f64(),
                    stats.sat.conflicts,
                    exchange.counts(),
                    exchange.imports(),
                ));
                report(answer)
            },
            |_, answer| {
                let validation = validate_answer(&snapshot, answer);
                *validated.lock().unwrap() = Some(started.elapsed().as_secs_f64());
                validation
            },
        );
        let published = started.elapsed().as_secs_f64();
        let (answer, winner) = match &outcome {
            Ok(Outcome::Published { worker, checked }) => (
                verdict(&Validation::Accepted(checked.clone())),
                worker.index() as i64,
            ),
            Ok(Outcome::Unknown(_)) => ("unknown".into(), -1),
            Ok(Outcome::Stopped(reason)) => (format!("stopped-{reason:?}"), -1),
            Ok(Outcome::Vetoed { failure, .. }) => (format!("vetoed-{failure:?}"), -1),
            Err(error) => (format!("error-{error:?}"), -1),
        };
        let mut fields = format!(
            "answer={}\twinner={winner}\tbase={based:.3}\tvalidated={:.3}\tpublished={published:.3}",
            answer.replace(' ', ""),
            validated.into_inner().unwrap().unwrap_or(-1.0),
        );
        for (index, traffic) in traffic.into_inner().unwrap().into_iter().enumerate() {
            let Some((ran, conflicts, counts, imports)) = traffic else {
                continue;
            };
            fields += &format!(
                "\tran{index}={ran:.3}\tconflicts{index}={conflicts}\tsent{index}={}\tfull{index}={}\t\
                 withheld{index}={}\timported{index}={}\trefused{index}={}\tforeign{index}={}",
                counts.sent,
                counts.full,
                counts.withheld,
                imports.imported,
                imports.refused,
                imports.foreign,
            );
        }
        row(fields);
    }

    pub(crate) mod cleanup_regressions {
        use super::*;

        thread_local! {
            static SECOND_STACK: Cell<Option<usize>> = const { Cell::new(None) };
            static BEFORE_DRAIN: RefCell<Option<Box<dyn FnMut()>>> = const { RefCell::new(None) };
        }

        use std::cell::Cell;

        pub(crate) fn requested_stack(worker: WorkerId, stack: usize) -> usize {
            if worker == WorkerId::Second {
                SECOND_STACK.get().unwrap_or(stack)
            } else {
                stack
            }
        }

        pub(crate) fn with_second_stack<T>(stack: usize, run: impl FnOnce() -> T) -> T {
            struct Restore(Option<usize>);
            impl Drop for Restore {
                fn drop(&mut self) {
                    SECOND_STACK.set(self.0);
                }
            }
            let _restore = Restore(SECOND_STACK.replace(Some(stack)));
            run()
        }

        pub(crate) fn before_lemma_drain() {
            BEFORE_DRAIN.with_borrow_mut(|hook| {
                if let Some(hook) = hook {
                    hook();
                }
            });
        }

        fn with_lemma_drain_hook<T>(hook: impl FnMut() + 'static, run: impl FnOnce() -> T) -> T {
            struct Restore(Option<Box<dyn FnMut()>>);
            impl Drop for Restore {
                fn drop(&mut self) {
                    BEFORE_DRAIN.set(self.0.take());
                }
            }
            let _restore = Restore(BEFORE_DRAIN.replace(Some(Box::new(hook))));
            run()
        }

        #[test]
        fn partial_start_preserves_checked_failure_after_join() {
            let ended = Arc::default();
            let outcome = run_two_workers::<Plain, _, _>(
                &unlimited(),
                [STACKS[0], NO_STACK],
                |_| {
                    count_thread_end(&ended);
                    Report::Failure("checked rejection")
                },
                accept,
            );
            assert_eq!(ended.load(Ordering::SeqCst), 1);
            assert!(
                matches!(
                    outcome,
                    Ok(Outcome::Vetoed {
                        failure: Failure::Worker {
                            worker: WorkerId::First,
                            cause: "checked rejection"
                        },
                        panic: None,
                    })
                ),
                "{outcome:?}"
            );
        }

        #[test]
        fn partial_start_preserves_unwinding_after_join() {
            let ended = Arc::default();
            let outcome = run_two_workers::<Plain, _, _>(
                &unlimited(),
                [STACKS[0], NO_STACK],
                |_| {
                    count_thread_end(&ended);
                    panic!("started worker failure")
                },
                accept,
            );
            assert_eq!(ended.load(Ordering::SeqCst), 1);
            let Ok(Outcome::Vetoed {
                failure: Failure::Unwound(WorkerId::First),
                panic: Some(payload),
            }) = outcome
            else {
                panic!("{outcome:?}");
            };
            assert_eq!(message(&*payload), Some("started worker failure"));
        }

        #[test]
        fn partial_start_without_a_failure_still_allows_fallback() {
            let ended = Arc::default();
            let outcome = run_two_workers::<Plain, _, _>(
                &unlimited(),
                [STACKS[0], NO_STACK],
                |seat| {
                    count_thread_end(&ended);
                    search(&seat);
                    Report::Unknown("stopped")
                },
                accept,
            );
            assert_eq!(ended.load(Ordering::SeqCst), 1);
            assert!(
                matches!(
                    outcome,
                    Err(RunError::Spawn {
                        worker: WorkerId::Second,
                        ..
                    })
                ),
                "{outcome:?}"
            );
        }

        struct UnwindingDrop;

        impl Drop for UnwindingDrop {
            fn drop(&mut self) {
                panic!("payload destructor ran");
            }
        }

        #[test]
        fn unselected_unwinding_payload_does_not_replace_checked_failure() {
            let outcome = run_two_workers::<Plain, _, _>(
                &unlimited(),
                STACKS,
                |seat| match seat.worker {
                    WorkerId::First => Report::Failure("selected checked failure"),
                    WorkerId::Second => {
                        search(&seat);
                        std::panic::panic_any(UnwindingDrop);
                    }
                },
                accept,
            );
            assert!(
                matches!(
                    outcome,
                    Ok(Outcome::Vetoed {
                        failure: Failure::Worker {
                            worker: WorkerId::First,
                            cause: "selected checked failure"
                        },
                        panic: None,
                    })
                ),
                "{outcome:?}"
            );
        }

        #[test]
        fn parent_unwinding_forgets_worker_payload_without_aborting() {
            const CHILD: &str = "AXIOM_PAYLOAD_DROP_CHILD";
            if std::env::var_os(CHILD).is_none() {
                let status = std::process::Command::new(std::env::current_exe().unwrap())
                    .args(["--exact", "engine::worker::scoped::tests::cleanup_regressions::parent_unwinding_forgets_worker_payload_without_aborting", "--nocapture"])
                    .env(CHILD, "1")
                    .status()
                    .unwrap();
                assert!(status.success(), "child failed: {status}");
                return;
            }
            let ended = Arc::default();
            let result = catch_unwind(AssertUnwindSafe(|| {
                run_two_workers::<Plain, _, _>(
                    &unlimited(),
                    STACKS,
                    |seat| {
                        count_thread_end(&ended);
                        match seat.worker {
                            WorkerId::First => Report::Candidate("validate"),
                            WorkerId::Second => {
                                search(&seat);
                                std::panic::panic_any(UnwindingDrop);
                            }
                        }
                    },
                    |_, _| panic!("parent validation failure"),
                )
            }));
            assert_eq!(ended.load(Ordering::SeqCst), 2);
            assert_eq!(
                message(&*result.unwrap_err()),
                Some("parent validation failure")
            );
        }

        #[test]
        fn observed_stop_precedes_queued_validation_and_joins_both_workers() {
            for _ in 0..16 {
                let (control, token) = cancellable();
                let ended = Arc::default();
                let mut validated = 0;
                let outcome = run_two_workers::<Plain, _, _>(
                    &control,
                    STACKS,
                    |seat| {
                        count_thread_end(&ended);
                        match seat.worker {
                            WorkerId::First => {
                                token.cancel();
                                Report::Candidate("queued")
                            }
                            WorkerId::Second => {
                                search(&seat);
                                Report::Unknown("stopped")
                            }
                        }
                    },
                    |worker, candidate| {
                        validated += 1;
                        accept(worker, candidate)
                    },
                );
                assert_eq!(validated, 0);
                assert_eq!(ended.load(Ordering::SeqCst), 2);
                assert!(
                    matches!(outcome, Ok(Outcome::Stopped(StopReason::Cancelled))),
                    "{outcome:?}"
                );
            }
        }

        #[test]
        fn asserted_boolean_changed_to_false_is_refused_by_original_query_validation() {
            let (snapshot, control) =
                captures("(declare-const p Bool)(assert p)(check-sat)").remove(0);
            let (answer, evidence) =
                solve_checked(&snapshot, &control, &mut EngineStats::default());
            let EngineAnswer::Sat(mut candidate) = answer else {
                panic!("the asserted Boolean is satisfiable");
            };
            let table = snapshot.term_table();
            let asserted = table.find(snapshot.assertions()[0].term).unwrap();
            candidate.set_value_for_test(asserted as usize, 0);
            assert_eq!(
                validate_answer(&snapshot, (EngineAnswer::Sat(candidate), evidence)),
                Validation::Rejected("original assertions")
            );
        }

        #[test]
        fn altered_clause_and_witness_are_refused_under_both_opposing_member_orders() {
            use crate::certify::TheoryPayload;
            let (snapshot, control) = captures(&nests(4, 3, true)).remove(0);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let found = ORDERS.map(|order| alone(&base, &snapshot, &control, order));
            for (finder, taker) in [(0, 1), (1, 0)] {
                let genuine = &found[finder].lemmas[0];
                let mut clause = genuine.clause().to_vec();
                clause[0].negated ^= true;
                let altered_clause = SharedLemma::new(clause.into(), genuine.witness()).unwrap();
                let TheoryPayload::QfUfOrderedConflict { literals, .. } = genuine.witness();
                let altered_witness = SharedLemma::new(
                    genuine.clause().into(),
                    &TheoryPayload::QfUfOrderedConflict {
                        literals: literals.clone(),
                        steps: Vec::new().into(),
                    },
                )
                .unwrap();
                let exchange = || LemmaExchange::over(&base).with_member_order(ORDERS[taker]);
                let (fresh_answer, fresh_stats, _) =
                    searched(&base, &snapshot, &control, exchange());
                let (answer, stats, packets) = searched(
                    &base,
                    &snapshot,
                    &control,
                    exchange().with_inbox(preloaded(&[altered_clause, altered_witness])),
                );
                assert_eq!(
                    packets.imports(),
                    ImportCounts {
                        refused: 2,
                        ..ImportCounts::default()
                    }
                );
                assert_eq!(
                    validate_answer(&snapshot, answer),
                    validate_answer(&snapshot, fresh_answer)
                );
                assert_eq!(format!("{:?}", stats.sat), format!("{:?}", fresh_stats.sat));
                assert_eq!(stats.vars, fresh_stats.vars);
                assert_eq!(stats.clauses, fresh_stats.clauses);
                assert_eq!(stats.symmetry_clauses, fresh_stats.symmetry_clauses);
                assert_eq!(stats.learned_equalities, fresh_stats.learned_equalities);
            }
        }

        fn lemma() -> SharedLemma {
            use crate::certify::TheoryPayload;
            use crate::engine::worker::exchange::SharedLiteral;
            let (snapshot, control) =
                captures("(declare-const p Bool)(assert p)(check-sat)").remove(0);
            let base = build_worker_base(snapshot, &control).unwrap();
            SharedLemma::new(
                vec![SharedLiteral {
                    atom: base.atoms()[0].atom,
                    negated: false,
                }]
                .into(),
                &TheoryPayload::QfUfOrderedConflict {
                    literals: Vec::new().into(),
                    steps: Vec::new().into(),
                },
            )
            .unwrap()
        }

        #[test]
        fn checked_search_stops_before_taking_a_full_preloaded_inbox() {
            let (snapshot, preparation) =
                captures("(declare-const p Bool)(assert p)(check-sat)").remove(0);
            let base = build_worker_base(snapshot.clone(), &preparation).unwrap();
            let (control, token) = cancellable();
            let packets: Vec<_> = (0..LEMMA_QUEUE).map(|_| lemma()).collect();
            let exchange = LemmaExchange::over(&base).with_inbox(preloaded(&packets));
            let (answer, _, exchange) = with_lemma_drain_hook(
                move || token.cancel(),
                || searched(&base, &snapshot, &control, exchange),
            );
            assert!(matches!(
                answer,
                (EngineAnswer::Stopped(StopReason::Cancelled), _)
            ));
            assert_eq!(exchange.imports(), ImportCounts::default());
        }

        #[test]
        fn full_batch_observes_search_stop_before_another_batch_starts() {
            let (snapshot, preparation) = captures(
                "(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
            )
            .remove(0);
            let base = build_worker_base(snapshot.clone(), &preparation).unwrap();
            let (control, token) = cancellable();
            let packets: Vec<_> = (0..2 * LEMMA_QUEUE).map(|_| lemma()).collect();
            let exchange = LemmaExchange::over(&base).with_inbox(preloaded(&packets));
            let boundaries = Arc::new(AtomicUsize::new(0));
            let polls = Arc::clone(&boundaries);
            let (answer, _, exchange) = with_lemma_drain_hook(
                move || {
                    if polls.fetch_add(1, Ordering::SeqCst) == 1 {
                        token.cancel();
                    }
                },
                || searched(&base, &snapshot, &control, exchange),
            );
            assert!(matches!(
                answer,
                (EngineAnswer::Stopped(StopReason::Cancelled), _)
            ));
            assert_eq!(boundaries.load(Ordering::SeqCst), 3);
            assert_eq!(
                exchange.imports(),
                ImportCounts {
                    foreign: LEMMA_QUEUE as u64,
                    ..ImportCounts::default()
                }
            );
        }

        #[test]
        fn checked_search_returns_at_stop_with_a_pending_lemma() {
            let (snapshot, preparation) = captures(
                "(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
            )
            .remove(0);
            let base = build_worker_base(snapshot.clone(), &preparation).unwrap();
            let (control, token) = cancellable();
            let (outbox, inbox) = sync_channel(LEMMA_QUEUE);
            for _ in 0..LEMMA_QUEUE - 1 {
                outbox.try_send(lemma()).unwrap();
            }
            let exchange = LemmaExchange::over(&base).with_inbox(inbox);
            let boundaries = Arc::new(AtomicUsize::new(0));
            let polls = Arc::clone(&boundaries);
            let (answer, _, exchange) = with_lemma_drain_hook(
                move || match polls.fetch_add(1, Ordering::SeqCst) {
                    1 => outbox.try_send(lemma()).unwrap(),
                    2 => token.cancel(),
                    _ => {}
                },
                || searched(&base, &snapshot, &control, exchange),
            );
            assert!(matches!(
                answer,
                (EngineAnswer::Stopped(StopReason::Cancelled), _)
            ));
            assert_eq!(boundaries.load(Ordering::SeqCst), 4);
            assert_eq!(
                exchange.imports(),
                ImportCounts {
                    foreign: (LEMMA_QUEUE - 1) as u64,
                    ..ImportCounts::default()
                }
            );
        }

        #[test]
        fn stopped_full_inbox_and_pending_lemma_are_not_taken() {
            use crate::engine::encode::worker_check::drain_lemmas;
            let (outbox, inbox) = sync_channel(LEMMA_QUEUE);
            for _ in 0..LEMMA_QUEUE {
                outbox.try_send(lemma()).unwrap();
            }
            let mut arrived = Some(lemma());
            let mut taken = 0;
            assert!(drain_lemmas(&inbox, &mut arrived, &mut || true, |_| {
                taken += 1
            }));
            assert_eq!(taken, 0);
            assert!(arrived.is_some());
            assert_eq!(inbox.try_iter().count(), LEMMA_QUEUE);
        }

        #[test]
        fn refilling_peer_cannot_extend_one_drain_past_capacity() {
            use crate::engine::encode::worker_check::drain_lemmas;
            let (outbox, inbox) = sync_channel(LEMMA_QUEUE);
            for _ in 0..LEMMA_QUEUE {
                outbox.try_send(lemma()).unwrap();
            }
            let mut arrived = Some(lemma());
            let mut taken = 0;
            let mut polls = 0;
            assert!(!drain_lemmas(
                &inbox,
                &mut arrived,
                &mut || {
                    polls += 1;
                    polls > LEMMA_QUEUE + 1
                },
                |_| {
                    taken += 1;
                    if taken > 1 {
                        outbox.try_send(lemma()).unwrap();
                    }
                }
            ));
            assert_eq!(taken, LEMMA_QUEUE);
            assert_eq!(polls, LEMMA_QUEUE);
            let mut after_stop = 0;
            assert!(drain_lemmas(&inbox, &mut arrived, &mut || true, |_| {
                after_stop += 1
            }));
            assert_eq!(after_stop, 0);
            assert_eq!(inbox.try_iter().count(), LEMMA_QUEUE);
        }
    }

    pub(super) use cleanup_regressions::requested_stack;
}
