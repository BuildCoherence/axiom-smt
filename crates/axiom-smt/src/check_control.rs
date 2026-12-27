use std::any::Any;
use std::cell::Cell;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::query::{CancellationToken, CheckLimits};

#[cfg(not(feature = "certify"))]
mod difference;
#[cfg(not(feature = "certify"))]
pub(crate) use difference::DifferenceSession;

/// An implemented resource whose check allowance was exhausted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceKind {
    Steps,
    Conflicts,
    IdentityCapacity,
    Memory,
}

/// The first observed reason a check stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopReason {
    Cancelled,
    TimedOut,
    ResourceExhausted(ResourceKind),
}

/// A producer's invalid input or cooperative stop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ProducerFailure<E> {
    Invalid(E),
    Stopped(StopReason),
}

impl<E> From<E> for ProducerFailure<E> {
    fn from(error: E) -> Self {
        Self::Invalid(error)
    }
}

/// Search event allowances for one check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ResourceLimits {
    pub steps: usize,
    pub conflicts: usize,
}

/// Rejection of a second search allowance binding.
#[cfg(any(test, feature = "proofs"))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ControlError {
    SearchAlreadyConfigured,
}

// Read at the first poll, then keep real-clock observations at most eight polls apart.
const REAL_CLOCK_POLL_INTERVAL: u8 = 8;

enum Clock {
    Real(Instant),
    #[cfg(test)]
    Test(std::rc::Rc<dyn Fn() -> Duration>),
}

type Disposal = Box<dyn FnOnce() + Send>;

struct WorkSlice {
    remaining: Cell<usize>,
    parent: Option<std::rc::Rc<WorkSlice>>,
}

impl WorkSlice {
    fn charge(&self) -> bool {
        let slices = || std::iter::successors(Some(self), |slice| slice.parent.as_deref());
        if slices().any(|slice| slice.remaining.get() == 0) {
            return false;
        }
        for slice in slices() {
            slice.remaining.set(slice.remaining.get() - 1);
        }
        true
    }
}

#[cfg(test)]
mod work_slice_tests {
    use super::*;

    #[test]
    fn completed_work_is_observed_at_the_next_poll() {
        let parent = CheckControl::new(&CheckLimits::default());
        assert!(!parent.has_work_slice());
        parent.account_work(usize::MAX);
        assert_eq!(parent.poll(), Ok(()));
        let child = parent.within_work(3);
        assert!(child.has_work_slice());
        child.account_work(0);
        child.account_work(2);
        assert!(!child.work_exhausted());
        assert_eq!(child.poll(), Ok(()));
        assert!(child.work_exhausted());
        assert!(!child.work_stopped());
        assert_eq!(
            child.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn completed_batches_charge_ancestors_even_after_a_local_cap_is_spent() {
        let parent = CheckControl::new(&CheckLimits::default());
        let outer = parent.within_work(10);
        let child = outer.within_work(1);
        child.account_work(2);
        assert!(child.work_exhausted());
        assert!(!child.work_stopped());
        child.account_work(3);
        assert_eq!(outer.work.as_ref().unwrap().remaining.get(), 5);
        child.account_work(usize::MAX);
        assert!(outer.work_exhausted());
        assert!(!outer.work_stopped());
        assert_eq!(
            outer.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn completed_work_does_not_charge_configured_search_events() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(64);
        child
            .configure_search(ResourceLimits {
                steps: 1,
                conflicts: 1,
            })
            .unwrap();
        child.account_work(10);
        assert_eq!(child.begin_step(), Ok(()));
        assert_eq!(child.consume_conflict(), Ok(()));
        assert_eq!(
            child.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert!(!child.work_exhausted());
        assert!(!child.work_stopped());
    }

    #[test]
    fn completed_work_neither_reads_the_clock_nor_hides_cancellation() {
        let calls = std::rc::Rc::new(Cell::new(0));
        let reads = calls.clone();
        let token = CancellationToken::new();
        let parent = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: Some(token.clone()),
            },
            move || {
                reads.set(reads.get() + 1);
                Duration::ZERO
            },
        );
        let child = parent.within_work(1);
        let before = calls.get();
        child.account_work(usize::MAX);
        assert_eq!(calls.get(), before);
        assert!(!child.work_stopped());
        token.cancel();
        assert_eq!(child.poll(), Err(StopReason::Cancelled));
        assert!(!child.work_stopped());
    }

    #[test]
    fn work_stop_observation_distinguishes_the_last_successful_poll() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(1);
        assert_eq!(child.poll(), Ok(()));
        assert!(child.work_exhausted());
        assert!(!child.work_stopped());
        assert_eq!(
            child.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert!(child.work_stopped());
        assert!(!parent.work_stopped());
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn shorter_descendant_deadlines_do_not_stop_the_parent() {
        let elapsed = std::rc::Rc::new(Cell::new(Duration::ZERO));
        let clock = elapsed.clone();
        let parent = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || clock.get(),
        );
        let child = parent.within(Duration::from_millis(250));
        elapsed.set(Duration::from_millis(500));
        assert_eq!(child.poll(), Err(StopReason::TimedOut));
        assert_eq!(parent.propagate_stop(&child), Ok(()));
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn inherited_deadlines_propagate_the_observed_stop() {
        let elapsed = std::rc::Rc::new(Cell::new(Duration::ZERO));
        let clock = elapsed.clone();
        let parent = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || clock.get(),
        );
        let child = parent.within(Duration::from_secs(2));
        elapsed.set(Duration::from_secs(2));
        assert_eq!(child.poll(), Err(StopReason::TimedOut));
        elapsed.set(Duration::ZERO);
        assert_eq!(parent.poll(), Ok(()));
        assert_eq!(parent.propagate_stop(&child), Err(StopReason::TimedOut));
        assert_eq!(parent.poll(), Err(StopReason::TimedOut));
    }

    #[test]
    fn local_work_caps_do_not_propagate_as_global_stops() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(0);
        assert_eq!(
            child.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert_eq!(parent.propagate_stop(&child), Ok(()));
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn work_exhaustion_observation_spends_no_work() {
        let parent = CheckControl::new(&CheckLimits::default());
        assert!(!parent.work_exhausted());
        assert!(parent.within_work(0).work_exhausted());
        let child = parent.within_work(1);
        assert!(!child.work_exhausted());
        assert!(!child.work_exhausted());
        assert_eq!(child.poll(), Ok(()));
        assert!(child.work_exhausted());
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn work_exhaustion_observation_sees_enclosing_slices() {
        let parent = CheckControl::new(&CheckLimits::default());
        let outer = parent.within_work(1);
        let child = outer.within_work(10);
        assert!(!child.work_exhausted());
        assert_eq!(outer.poll(), Ok(()));
        assert!(child.work_exhausted());
        assert!(!parent.work_exhausted());
    }

    #[test]
    fn search_step_exhaustion_does_not_exhaust_polling_work() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(10);
        child
            .configure_search(ResourceLimits {
                steps: 0,
                conflicts: usize::MAX,
            })
            .unwrap();
        assert_eq!(
            child.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert!(!child.work_exhausted());
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn child_work_exhaustion_preserves_the_parent_check() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(2);
        assert_eq!(child.poll(), Ok(()));
        assert_eq!(child.poll(), Ok(()));
        let exhausted = Err(StopReason::ResourceExhausted(ResourceKind::Steps));
        assert_eq!(child.poll(), exhausted);
        assert_eq!(child.poll(), exhausted);
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn nested_and_captured_controls_share_the_outer_work() {
        let parent = CheckControl::new(&CheckLimits::default());
        let outer = parent.within_work(2);
        let child = outer.within_work(10);
        let (_, captured) = child.capture_control();
        assert_eq!(captured.poll(), Ok(()));
        assert_eq!(outer.poll(), Ok(()));
        assert_eq!(
            child.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert_eq!(
            outer.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn cancellation_and_timeout_keep_priority_over_zero_work() {
        let token = crate::query::CancellationToken::new();
        let parent = CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            timeout: Some(Duration::ZERO),
        });
        token.cancel();
        assert_eq!(parent.within_work(0).poll(), Err(StopReason::Cancelled));
        let timed = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        });
        assert_eq!(timed.within_work(0).poll(), Err(StopReason::TimedOut));
    }
}

const DISPOSAL_STACK_BYTES: usize = 2 * 1024 * 1024;
static DISPOSAL_WORKER: std::sync::OnceLock<Option<std::sync::mpsc::SyncSender<Disposal>>> =
    std::sync::OnceLock::new();

fn disposal_worker() -> Option<&'static std::sync::mpsc::SyncSender<Disposal>> {
    use std::sync::mpsc;

    DISPOSAL_WORKER
        .get_or_init(|| {
            let (sender, receiver) = mpsc::sync_channel::<Disposal>(1);
            std::thread::Builder::new()
                .name("axiom-disposal".into())
                .stack_size(DISPOSAL_STACK_BYTES)
                .spawn(move || {
                    while let Ok(dispose) = receiver.recv() {
                        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(dispose));
                    }
                })
                .ok()
                .map(|_| sender)
        })
        .as_ref()
}

pub(crate) fn defer_drop<T: Send + 'static>(value: T) {
    if let Some(worker) = disposal_worker() {
        if let Err(error) = worker.send(Box::new(move || drop(value))) {
            (error.0)();
        }
    } else {
        drop(value);
    }
}

pub(crate) fn finish_disposal() {
    if let Some(Some(worker)) = DISPOSAL_WORKER.get() {
        let (finished, completion) = std::sync::mpsc::sync_channel(0);
        if worker
            .send(Box::new(move || {
                let _ = finished.send(());
            }))
            .is_ok()
        {
            let _ = completion.recv();
        }
    }
}

/// The previous check's small engine remains, owned until the next check reclaims the slot or a
/// session drop frees it; the binary's own exit path skips the drop.
#[allow(
    dead_code,
    reason = "The erased contents are dropped, never read after parking."
)]
pub(crate) struct ParkedRemains(Box<dyn Any + Send + Sync>);

#[cfg(test)]
pub(crate) static PARK_DROP_COUNT: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

impl ParkedRemains {
    pub(crate) fn new<T: Any + Send + Sync + 'static>(remains: T) -> Self {
        Self(Box::new(remains))
    }

    #[cfg(test)]
    pub(crate) fn as_any(&self) -> &dyn Any {
        // References the contents, not the Box: `&self.0` would coerce the Box itself to `dyn Any`
        // (every sized type is `Any`) and report the Box's type id, not the parked value's.
        &*self.0
    }
}

#[cfg(test)]
impl Drop for ParkedRemains {
    fn drop(&mut self) {
        // Prints a marker to stderr when these remains are freed, under the probe variable.
        if std::env::var_os("AXIOM_PARK_DROP_PROBE").is_some() {
            let _ = std::io::Write::write_all(&mut std::io::stderr().lock(), b"park-dropped\n");
        }
        PARK_DROP_COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}

/// One synchronous check's clock, cancellation signal, and resource meter.
pub(crate) struct CheckControl {
    clock: Clock,
    work: Option<std::rc::Rc<WorkSlice>>,
    #[cfg(not(feature = "certify"))]
    difference: Option<std::rc::Rc<difference::Observation>>,
    simple: bool,
    memory_signal: Option<Arc<AtomicU8>>,
    /// The process runtime `memory_signal` was taken from, for checks this check starts.
    runtime: Option<crate::__runtime::RuntimeResources>,
    unmonitored_memory: AtomicU8,
    limits: CheckLimits,
    resources: Cell<Option<ResourceLimits>>,
    steps: Cell<usize>,
    conflicts: Cell<usize>,
    exhausted: Cell<Option<ResourceKind>>,
    stopped: Cell<Option<StopReason>>,
    polls_until_read: Cell<u8>,
    #[cfg(test)]
    real_clock_reads: Cell<usize>,
}

impl std::fmt::Debug for CheckControl {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CheckControl")
            .field("limits", &self.limits)
            .field("resources", &self.resources)
            .field("steps", &self.steps)
            .field("conflicts", &self.conflicts)
            .field("stopped", &self.stopped)
            .finish_non_exhaustive()
    }
}

impl CheckControl {
    /// Starts one check clock with its cancellation and timeout limits.
    #[allow(clippy::disallowed_methods, reason = "R B028")]
    pub(crate) fn new(limits: &CheckLimits) -> Self {
        Self::with_clock(limits, Clock::Real(Instant::now()))
    }

    pub(crate) fn with_runtime(
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Self {
        let mut control = Self::new(limits);
        control.memory_signal = runtime
            .as_ref()
            .map(crate::__runtime::RuntimeResources::pressure_flag);
        control.runtime = runtime;
        control
    }

    fn with_clock(limits: &CheckLimits, clock: Clock) -> Self {
        Self {
            clock,
            work: None,
            #[cfg(not(feature = "certify"))]
            difference: None,
            simple: limits.cancellation.is_none() && limits.timeout.is_none(),
            memory_signal: None,
            runtime: None,
            unmonitored_memory: AtomicU8::new(crate::__runtime::UNMONITORED_LEVEL),
            limits: limits.clone(),
            resources: Cell::new(None),
            steps: Cell::new(0),
            conflicts: Cell::new(0),
            exhausted: Cell::new(None),
            stopped: Cell::new(None),
            polls_until_read: Cell::new(0),
            #[cfg(test)]
            real_clock_reads: Cell::new(0),
        }
    }

    #[cfg(test)]
    pub(crate) fn with_test_clock(
        limits: &CheckLimits,
        elapsed: impl Fn() -> Duration + 'static,
    ) -> Self {
        Self::with_clock(limits, Clock::Test(std::rc::Rc::new(elapsed)))
    }

    /// Polls without spending a search event allowance.
    pub(crate) fn poll(&self) -> Result<(), StopReason> {
        if let Some(work) = &self.work {
            if self.stopped.get().is_none() && self.exhausted.get().is_none() && !work.charge() {
                self.exhausted.set(Some(ResourceKind::Steps));
            }
        }
        let flag = self
            .memory_signal
            .as_deref()
            .unwrap_or(&self.unmonitored_memory);
        let memory = flag.load(Ordering::Relaxed) & crate::__runtime::PRESSURE != 0;
        let stopped = self.stopped.get();
        let exhausted = self.exhausted.get();
        if stopped.is_none() & self.simple & !memory & exhausted.is_none() {
            return Ok(());
        }
        if let Some(reason) = stopped {
            return Err(reason);
        }
        let reason = if self
            .limits
            .cancellation
            .as_ref()
            .is_some_and(|token| token.is_cancelled())
        {
            Some(StopReason::Cancelled)
        } else if self
            .limits
            .timeout
            .is_some_and(|timeout| self.timed_out(timeout))
        {
            Some(StopReason::TimedOut)
        } else if memory {
            Some(StopReason::ResourceExhausted(ResourceKind::Memory))
        } else {
            exhausted.map(StopReason::ResourceExhausted)
        };
        if let Some(reason) = reason {
            let reason = match reason {
                StopReason::ResourceExhausted(kind) => self.resource_stop_reason(kind),
                reason => reason,
            };
            self.stopped.set(Some(reason));
            Err(reason)
        } else {
            Ok(())
        }
    }

    // Keep the common polling path small enough to inline.
    #[cold]
    #[inline(never)]
    fn timed_out(&self, timeout: Duration) -> bool {
        #[allow(clippy::disallowed_methods, reason = "R B029")]
        match &self.clock {
            Clock::Real(start) => {
                let remaining = self.polls_until_read.get();
                if remaining != 0 {
                    self.polls_until_read.set(remaining - 1);
                    return false;
                }
                self.polls_until_read.set(REAL_CLOCK_POLL_INTERVAL - 1);
                #[cfg(test)]
                self.real_clock_reads.set(self.real_clock_reads.get() + 1);
                start.elapsed() >= timeout
            }
            #[cfg(test)]
            Clock::Test(now) => now() >= timeout,
        }
    }

    #[cold]
    #[inline(never)]
    fn resource_stop_reason(&self, kind: ResourceKind) -> StopReason {
        if let Some(timeout) = self.limits.timeout {
            // A scheduled read leaves the countdown at the full interval.
            if self.polls_until_read.get() != REAL_CLOCK_POLL_INTERVAL - 1 {
                match &self.clock {
                    Clock::Real(start) => {
                        #[cfg(test)]
                        self.real_clock_reads.set(self.real_clock_reads.get() + 1);
                        #[allow(clippy::disallowed_methods, reason = "R B030")]
                        if start.elapsed() >= timeout {
                            return StopReason::TimedOut;
                        }
                    }
                    #[cfg(test)]
                    Clock::Test(_) => {}
                }
            }
        }
        StopReason::ResourceExhausted(kind)
    }

    /// Binds search allowances once to this check's meter.
    #[cfg(any(test, feature = "proofs"))]
    pub(crate) fn configure_search(&self, limits: ResourceLimits) -> Result<(), ControlError> {
        if self.resources.get().is_some() {
            return Err(ControlError::SearchAlreadyConfigured);
        }
        self.resources.set(Some(limits));
        Ok(())
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn configured_search(&self) -> Option<ResourceLimits> {
        self.resources.get()
    }

    /// Charges an entered search step at its existing boundary.
    #[cfg(any(test, feature = "proofs"))]
    pub(crate) fn begin_step(&self) -> Result<(), StopReason> {
        self.charge(&self.steps, |limits| limits.steps, ResourceKind::Steps)
    }

    /// Charges a consumed conflict at its existing boundary.
    #[cfg(any(test, feature = "proofs"))]
    pub(crate) fn consume_conflict(&self) -> Result<(), StopReason> {
        self.charge(
            &self.conflicts,
            |limits| limits.conflicts,
            ResourceKind::Conflicts,
        )
    }

    #[cfg(any(test, feature = "proofs"))]
    fn charge(
        &self,
        counter: &Cell<usize>,
        allowance: impl FnOnce(ResourceLimits) -> usize,
        kind: ResourceKind,
    ) -> Result<(), StopReason> {
        self.poll()?;
        let limit = allowance(self.resources.get().expect("search allowances configured"));
        if counter.get() >= limit {
            return self.exhaust(kind);
        }
        counter.set(counter.get() + 1);
        Ok(())
    }

    /// Latches exhaustion of an implemented capacity and observes stop priority.
    pub(crate) fn exhaust(&self, kind: ResourceKind) -> Result<(), StopReason> {
        self.exhausted.set(Some(kind));
        self.poll()
    }

    /// The process runtime a check this check starts observes, if this check has one.
    pub(crate) fn runtime(&self) -> Option<crate::__runtime::RuntimeResources> {
        self.runtime.clone()
    }

    /// The cancellation a check this check starts observes, if this check has one.
    pub(crate) fn cancellation(&self) -> Option<CancellationToken> {
        self.limits.cancellation.clone()
    }

    /// The time left before this check's timeout, if it has one.
    pub(crate) fn remaining(&self) -> Option<Duration> {
        let timeout = self.limits.timeout?;
        #[allow(clippy::disallowed_methods, reason = "R B032")]
        let elapsed = match &self.clock {
            Clock::Real(start) => start.elapsed(),
            #[cfg(test)]
            Clock::Test(now) => now(),
        };
        Some(timeout.saturating_sub(elapsed))
    }

    /// Returns the number of accepted search steps.
    #[cfg(test)]
    pub(crate) fn steps(&self) -> usize {
        self.steps.get()
    }

    /// Returns the number of consumed conflicts.
    #[cfg(test)]
    pub(crate) fn conflicts(&self) -> usize {
        self.conflicts.get()
    }

    /// Returns the time since this check started, on its clock.
    pub(crate) fn elapsed(&self) -> Duration {
        #[allow(clippy::disallowed_methods, reason = "R B034")]
        match &self.clock {
            Clock::Real(start) => start.elapsed(),
            #[cfg(test)]
            Clock::Test(now) => now(),
        }
    }

    /// Returns a control of this check that also times out once `budget` has passed from now. It
    /// starts from this check's clock, signals, allowances and stop state; what it spends and
    /// latches stays its own, except that polling work remains shared.
    pub(crate) fn within(&self, budget: Duration) -> Self {
        let (mut limits, mut control) = self.capture_control();
        let deadline = self.elapsed().saturating_add(budget);
        limits.timeout = Some(
            limits
                .timeout
                .map_or(deadline, |timeout| timeout.min(deadline)),
        );
        control.simple = false;
        control.limits = limits;
        control
    }

    /// Caps this control at a deadline from the same check, preserving shared polling work.
    pub(crate) fn within_deadline_of(&self, other: &Self) -> Self {
        let (mut limits, mut control) = self.capture_control();
        if let Some(deadline) = other.limits.timeout {
            limits.timeout = Some(limits.timeout.map_or(deadline, |own| own.min(deadline)));
            control.simple = false;
            control.limits = limits;
        }
        control
    }

    /// Limits polling work in this child and every control captured from it.
    pub(crate) fn within_work(&self, work: usize) -> Self {
        let (_, mut control) = self.capture_control();
        control.work = Some(std::rc::Rc::new(WorkSlice {
            remaining: Cell::new(work),
            parent: control.work,
        }));
        control
    }

    pub(crate) fn has_work_slice(&self) -> bool {
        self.work.is_some()
    }

    /// Charges a completed atomic batch without interrupting it or spending search events.
    pub(crate) fn account_work(&self, work: usize) {
        if work == 0 {
            return;
        }
        for slice in std::iter::successors(self.work.as_deref(), |slice| slice.parent.as_deref()) {
            slice
                .remaining
                .set(slice.remaining.get().saturating_sub(work));
        }
    }

    /// Whether this control or an enclosing polling-work slice has no work left.
    pub(crate) fn work_exhausted(&self) -> bool {
        std::iter::successors(self.work.as_deref(), |slice| slice.parent.as_deref())
            .any(|slice| slice.remaining.get() == 0)
    }

    /// The tightest polling-work allowance left across this control's slice chain, or `None`
    /// when no slice bounds it.
    pub(crate) fn work_remaining(&self) -> Option<usize> {
        std::iter::successors(self.work.as_deref(), |slice| slice.parent.as_deref())
            .map(|slice| slice.remaining.get())
            .min()
    }

    /// Whether polling work stopped this control after a failed poll.
    pub(crate) fn work_stopped(&self) -> bool {
        self.work_exhausted()
            && self.stopped.get() == Some(StopReason::ResourceExhausted(ResourceKind::Steps))
    }

    /// Preserves a descendant's global stop without inheriting its shorter deadline.
    pub(crate) fn propagate_stop(&self, child: &Self) -> Result<(), StopReason> {
        if child.stopped.get() == Some(StopReason::TimedOut)
            && child.limits.timeout != self.limits.timeout
        {
            return Ok(());
        }
        if let Some(
            reason @ (StopReason::Cancelled
            | StopReason::TimedOut
            | StopReason::ResourceExhausted(ResourceKind::Memory)),
        ) = child.stopped.get()
        {
            let reason = self.stopped.get().unwrap_or(reason);
            self.stopped.set(Some(reason));
            return Err(reason);
        }
        Ok(())
    }

    /// Returns what another thread of this check builds its control from. A test clock stays on
    /// its thread and has no origin.
    #[cfg(any(test, feature = "two-worker"))]
    pub(crate) fn origin(&self) -> Option<StopOrigin> {
        match &self.clock {
            Clock::Real(start) => Some(StopOrigin {
                start: *start,
                timeout: self.limits.timeout,
                memory_signal: self.memory_signal.clone(),
            }),
            #[cfg(test)]
            Clock::Test(_) => None,
        }
    }

    /// Builds the calling thread's control of the origin's check. The control measures the
    /// check's timeout from the check's start and observes `cancellation` in place of the check's
    /// own token.
    #[cfg(any(test, feature = "two-worker"))]
    pub(crate) fn with_origin(origin: &StopOrigin, cancellation: CancellationToken) -> Self {
        let mut control = Self::with_clock(
            &CheckLimits {
                timeout: origin.timeout,
                cancellation: Some(cancellation),
            },
            Clock::Real(origin.start),
        );
        control.memory_signal = origin.memory_signal.clone();
        control
    }
}

/// One check's start, timeout, and memory signal, shared with the threads that work on the check.
#[cfg(any(test, feature = "two-worker"))]
pub(crate) struct StopOrigin {
    start: Instant,
    timeout: Option<Duration>,
    memory_signal: Option<Arc<AtomicU8>>,
}

impl CheckControl {
    /// Lends the check's polling state to the owned query-capture API. Capture
    /// spends no search events; its control keeps the same deadline and signals.
    pub(crate) fn capture_control(&self) -> (CheckLimits, Self) {
        let clock = match &self.clock {
            Clock::Real(start) => Clock::Real(*start),
            #[cfg(test)]
            Clock::Test(now) => Clock::Test(std::rc::Rc::clone(now)),
        };
        let mut control = Self::with_clock(&self.limits, clock);
        control.work = self.work.clone();
        #[cfg(not(feature = "certify"))]
        {
            control.difference = self.difference.clone();
        }
        control.memory_signal = self.memory_signal.clone();
        control.runtime = self.runtime.clone();
        control.unmonitored_memory.store(
            self.unmonitored_memory.load(Ordering::Relaxed),
            Ordering::Relaxed,
        );
        control.resources.set(self.resources.get());
        control.steps.set(self.steps.get());
        control.conflicts.set(self.conflicts.get());
        control.exhausted.set(self.exhausted.get());
        control.stopped.set(self.stopped.get());
        (self.limits.clone(), control)
    }
}

#[cfg(test)]
pub(crate) mod test_work {
    use std::cell::Cell;

    pub(crate) struct Counter(Cell<Option<usize>>);

    impl Counter {
        pub(crate) const fn new() -> Self {
            Self(Cell::new(None))
        }

        pub(crate) fn step(&self) {
            if let Some(value) = self.0.get() {
                self.0.set(Some(value + 1));
            }
        }

        /// Measures this scope's steps, restoring any enclosing scope on return or unwind.
        pub(crate) fn measure<R>(&self, action: impl FnOnce() -> R) -> (R, usize) {
            struct Reset<'a> {
                counter: &'a Counter,
                previous: Option<usize>,
            }
            impl Drop for Reset<'_> {
                fn drop(&mut self) {
                    self.counter.0.set(self.previous);
                }
            }
            let _reset = Reset {
                counter: self,
                previous: self.0.replace(Some(0)),
            };
            let result = action();
            (result, self.0.get().unwrap())
        }
    }

    #[test]
    fn scopes_count_steps_and_preserve_return_values() {
        let counter = Counter::new();
        counter.step();
        assert_eq!(counter.0.get(), None);
        assert_eq!(
            counter.measure(|| {
                counter.step();
                counter.step();
                "result"
            }),
            ("result", 2)
        );
        counter.step();
        assert_eq!(counter.0.get(), None);
        assert_eq!(counter.measure(|| ()), ((), 0));
    }

    #[test]
    fn nested_scopes_restore_the_enclosing_count() {
        let counter = Counter::new();
        assert_eq!(
            counter.measure(|| {
                counter.step();
                assert_eq!(counter.measure(|| counter.step()), ((), 1));
                assert_eq!(counter.0.get(), Some(1));
                counter.step();
            }),
            ((), 2)
        );
        assert_eq!(counter.0.get(), None);
    }

    #[test]
    fn unwinding_restores_enclosing_and_inactive_scopes() {
        use std::panic::{catch_unwind, AssertUnwindSafe};

        let counter = Counter::new();
        let panic_in_scope = || {
            counter.measure(|| {
                counter.step();
                panic!("work counter unwind");
            });
        };
        assert_eq!(
            counter.measure(|| {
                counter.step();
                assert!(catch_unwind(AssertUnwindSafe(panic_in_scope)).is_err());
                assert_eq!(counter.0.get(), Some(1));
                counter.step();
            }),
            ((), 2)
        );
        assert!(catch_unwind(AssertUnwindSafe(panic_in_scope)).is_err());
        assert_eq!(counter.0.get(), None);
        assert_eq!(counter.measure(|| counter.step()), ((), 1));
    }

    #[test]
    fn thread_local_scopes_are_independent() {
        thread_local! {
            static COUNTER: Counter = const { Counter::new() };
        }

        assert_eq!(
            COUNTER.with(|counter| counter.measure(|| {
                counter.step();
                let child = std::thread::spawn(|| {
                    COUNTER.with(|counter| {
                        assert_eq!(counter.0.get(), None);
                        counter.measure(|| {
                            counter.step();
                            counter.step();
                            counter.step();
                        })
                    })
                });
                assert_eq!(child.join().unwrap(), ((), 3));
                assert_eq!(counter.0.get(), Some(1));
                counter.step();
            })),
            ((), 2)
        );
    }
}

#[cfg(test)]
pub(crate) mod test_allocations {
    use std::cell::Cell;

    struct CountingAllocator;

    thread_local! {
        static ALLOCATIONS: Cell<Option<usize>> = const { Cell::new(None) };
        static REFUSED_FROM: Cell<usize> = const { Cell::new(usize::MAX) };
    }

    /// Whether this thread's allocator refuses a request of `size` bytes.
    fn refused(size: usize) -> bool {
        REFUSED_FROM.with(|limit| size >= limit.get())
    }

    #[global_allocator]
    static TEST_ALLOCATOR: CountingAllocator = CountingAllocator;

    unsafe impl std::alloc::GlobalAlloc for CountingAllocator {
        unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
            count_allocation();
            if refused(layout.size()) {
                return std::ptr::null_mut();
            }
            std::alloc::GlobalAlloc::alloc(&std::alloc::System, layout)
        }

        unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
            count_allocation();
            if refused(layout.size()) {
                return std::ptr::null_mut();
            }
            std::alloc::GlobalAlloc::alloc_zeroed(&std::alloc::System, layout)
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, size: usize) -> *mut u8 {
            count_allocation();
            if refused(size) {
                return std::ptr::null_mut();
            }
            std::alloc::GlobalAlloc::realloc(&std::alloc::System, ptr, layout, size)
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
            std::alloc::GlobalAlloc::dealloc(&std::alloc::System, ptr, layout);
        }
    }

    fn count_allocation() {
        ALLOCATIONS.with(|count| {
            if let Some(value) = count.get() {
                count.set(Some(value + 1));
            }
        });
    }

    /// The allocations counted so far inside `measured_allocations`, or `None` outside it.
    pub(crate) fn allocations_so_far() -> Option<usize> {
        ALLOCATIONS.with(Cell::get)
    }

    pub(crate) fn without_counting<T>(action: impl FnOnce() -> T) -> T {
        struct Reset(Option<usize>);
        impl Drop for Reset {
            fn drop(&mut self) {
                ALLOCATIONS.with(|count| count.set(self.0));
            }
        }
        let _reset = Reset(ALLOCATIONS.with(|count| count.replace(None)));
        action()
    }

    #[test]
    fn reference_allocations_preserve_the_enclosing_counter() {
        assert!(allocations_so_far().is_none());
        assert_eq!(
            measured_allocations(|| {
                std::hint::black_box(Vec::<u8>::with_capacity(32));
                without_counting(|| {
                    assert!(allocations_so_far().is_none());
                    std::hint::black_box(Vec::<u8>::with_capacity(32));
                });
                std::hint::black_box(Vec::<u8>::with_capacity(32));
            }),
            2
        );
        without_counting(|| assert!(allocations_so_far().is_none()));
        assert!(allocations_so_far().is_none());
    }

    #[test]
    fn reference_allocations_restore_counting_after_unwinding() {
        measured_allocations(|| {
            assert!(
                std::panic::catch_unwind(|| without_counting(|| panic!("reference check")))
                    .is_err()
            );
            let before = allocations_so_far().unwrap();
            std::hint::black_box(Vec::<u8>::with_capacity(32));
            assert_eq!(allocations_so_far(), Some(before + 1));
        });
        assert!(allocations_so_far().is_none());
    }

    /// Runs `action` with this thread's allocator refusing every request of `bytes` or more, as an
    /// allocator at its limit does; a fallible reservation sees the refusal, an infallible one aborts.
    pub(crate) fn refusing_allocations_from<T>(bytes: usize, action: impl FnOnce() -> T) -> T {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                REFUSED_FROM.with(|limit| limit.set(usize::MAX));
            }
        }
        REFUSED_FROM.with(|limit| limit.set(bytes));
        let _reset = Reset;
        action()
    }

    pub(crate) fn measured_allocations(action: impl FnOnce()) -> usize {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ALLOCATIONS.with(|count| count.set(None));
            }
        }
        ALLOCATIONS.with(|count| count.set(Some(0)));
        let _reset = Reset;
        action();
        ALLOCATIONS.with(|count| count.get().unwrap())
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;

    use super::*;
    use crate::query::CancellationToken;

    #[test]
    fn remaining_is_the_timeout_less_the_elapsed_time() {
        let elapsed = Rc::new(Cell::new(Duration::from_secs(3)));
        let clock = Rc::clone(&elapsed);
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(10)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, move || clock.get());
        assert_eq!(control.remaining(), Some(Duration::from_secs(7)));
        elapsed.set(Duration::from_secs(12));
        assert_eq!(control.remaining(), Some(Duration::ZERO));
        let unlimited = CheckControl::new(&CheckLimits::default());
        assert_eq!(unlimited.remaining(), None);
    }

    #[test]
    fn a_captured_deadline_is_absolute_and_never_extends_the_current_deadline() {
        for (own, other, expected) in [
            (None, None, None),
            (None, Some(2), Some(2)),
            (Some(1), Some(2), Some(1)),
            (Some(3), Some(2), Some(2)),
            (Some(3), None, Some(3)),
        ] {
            let elapsed = Rc::new(Cell::new(Duration::ZERO));
            let reads = Rc::new(Cell::new(0));
            let clock = elapsed.clone();
            let calls = reads.clone();
            let control = CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: own.map(Duration::from_secs),
                    ..CheckLimits::default()
                },
                move || {
                    calls.set(calls.get() + 1);
                    clock.get()
                },
            );
            let (_, mut deadline) = control.capture_control();
            deadline.limits.timeout = other.map(Duration::from_secs);
            let bounded = control.within_deadline_of(&deadline);
            assert_eq!(reads.get(), 0);
            assert_eq!(bounded.poll(), Ok(()));
            if let Some(expected) = expected {
                elapsed.set(Duration::from_secs(expected));
                assert_eq!(bounded.poll(), Err(StopReason::TimedOut));
            } else {
                elapsed.set(Duration::MAX);
                assert_eq!(bounded.poll(), Ok(()));
                assert_eq!(reads.get(), 0);
            }
        }
    }

    #[test]
    fn a_captured_deadline_preserves_the_enclosing_polling_work_slice() {
        let parent = CheckControl::new(&CheckLimits::default());
        let child = parent.within_work(2);
        let bounded = child.within_deadline_of(&parent);
        assert_eq!(bounded.poll(), Ok(()));
        assert_eq!(child.poll(), Ok(()));
        assert_eq!(
            bounded.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        assert!(bounded.work_stopped());
        assert!(child.work_exhausted());
        assert!(!child.work_stopped());
        assert_eq!(parent.poll(), Ok(()));
    }

    #[test]
    fn a_captured_deadline_preserves_cancellation_and_memory_signals() {
        let (control, token, _) = unsampled_control();
        let child = control.within_work(8);
        let bounded = child.within_deadline_of(&control.within(Duration::from_secs(1)));
        token.cancel();
        assert_eq!(bounded.poll(), Err(StopReason::Cancelled));

        let (control, _, pressure) = unsampled_control();
        let child = control.within_work(8);
        let bounded = child.within_deadline_of(&control.within(Duration::from_secs(1)));
        pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
        assert_eq!(
            bounded.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }

    #[test]
    fn captured_and_bounded_controls_keep_the_runtime() {
        let governor = crate::__runtime::MemoryGovernor::with_main_thread_pressure_reader(
            crate::__runtime::AccountingScope::ProcessOnly,
            || Ok(false),
        );
        let runtime = governor.resources();
        let original = CheckControl::with_runtime(&CheckLimits::default(), Some(runtime.clone()));
        let (_, captured) = original.capture_control();
        let bounded = original.within(Duration::from_secs(1));
        for control in [&captured, &bounded] {
            let inherited = control.runtime().expect("the parent's runtime");
            assert!(Arc::ptr_eq(
                &runtime.pressure_flag(),
                &inherited.pressure_flag()
            ));
            runtime
                .pressure_flag()
                .store(crate::__runtime::PRESSURE, Ordering::Relaxed);
            assert!(inherited.memory_pressure());
            assert_eq!(
                control.poll(),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            runtime.pressure_flag().store(0, Ordering::Relaxed);
        }
        let (_, captured) = CheckControl::new(&CheckLimits::default()).capture_control();
        assert!(captured.runtime().is_none());
    }

    #[test]
    fn a_bounded_control_times_out_at_its_budget_from_now() {
        let elapsed = Rc::new(Cell::new(Duration::from_secs(1)));
        let clock = Rc::clone(&elapsed);
        let check = CheckControl::with_test_clock(&CheckLimits::default(), move || clock.get());
        let bounded = check.within(Duration::from_secs(3));
        elapsed.set(Duration::from_secs(3));
        assert_eq!(bounded.poll(), Ok(()));
        elapsed.set(Duration::from_secs(4));
        assert_eq!(bounded.poll(), Err(StopReason::TimedOut));
        assert_eq!(check.poll(), Ok(()));
    }

    #[test]
    fn a_bounded_control_keeps_the_check_deadline_when_it_comes_first() {
        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let clock = Rc::clone(&elapsed);
        let check = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(2)),
                ..CheckLimits::default()
            },
            move || clock.get(),
        );
        let bounded = check.within(Duration::from_secs(5));
        elapsed.set(Duration::from_secs(2));
        assert_eq!(bounded.poll(), Err(StopReason::TimedOut));
    }

    #[cfg(feature = "certify")]
    #[test]
    fn capture_control_preserves_the_original_deadline() {
        let mut original = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        });
        original.clock = Clock::Real(Instant::now() - Duration::from_secs(2));
        let (limits, capture) = original.capture_control();
        assert_eq!(limits.timeout, Some(Duration::from_secs(1)));
        assert_eq!(capture.poll(), Err(StopReason::TimedOut));
        assert!(CheckControl::new(&CheckLimits::default()).poll().is_ok());
    }

    #[cfg(feature = "certify")]
    #[test]
    fn capture_control_observes_the_same_test_clock_and_cancellation() {
        let elapsed = Rc::new(Cell::new(Duration::ZERO));
        let token = CancellationToken::new();
        let clock = Rc::clone(&elapsed);
        let original = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: Some(token.clone()),
            },
            move || clock.get(),
        );
        let (_, capture) = original.capture_control();
        elapsed.set(Duration::from_secs(2));
        assert_eq!(capture.poll(), Err(StopReason::TimedOut));
        elapsed.set(Duration::ZERO);
        let (_, capture) = original.capture_control();
        token.cancel();
        assert_eq!(capture.poll(), Err(StopReason::Cancelled));
        assert!(CheckControl::new(&CheckLimits::default()).poll().is_ok());
    }

    #[cfg(feature = "certify")]
    #[test]
    fn capture_control_preserves_a_latched_resource_stop_and_memory_signal() {
        let mut original = CheckControl::new(&CheckLimits::default());
        let signal = Arc::new(AtomicU8::new(crate::__runtime::UNMONITORED_LEVEL));
        original.memory_signal = Some(Arc::clone(&signal));
        let (_, capture) = original.capture_control();
        signal.fetch_or(crate::__runtime::PRESSURE, Ordering::Relaxed);
        assert_eq!(
            capture.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        original.memory_signal = None;
        original.exhausted.set(Some(ResourceKind::Steps));
        let (_, capture) = original.capture_control();
        assert_eq!(
            capture.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
        original.exhausted.set(None);
        original.stopped.set(Some(StopReason::Cancelled));
        let (_, capture) = original.capture_control();
        assert_eq!(capture.poll(), Err(StopReason::Cancelled));
        assert!(CheckControl::new(&CheckLimits::default()).poll().is_ok());
    }

    fn expire_real_clock(control: &mut CheckControl) {
        let Clock::Real(start) = &mut control.clock else {
            panic!("expected real clock");
        };
        *start = Instant::now() - control.limits.timeout.unwrap();
    }

    #[test]
    fn runtime_controls_and_repeated_session_checks_read_independently() {
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..CheckLimits::default()
        };
        let first = CheckControl::with_runtime(&limits, None);
        first.poll().unwrap();
        let mut session = crate::session::Session::new();
        for _ in 0..2 {
            let prepared = session
                .prepare_controlled_query(&[], limits.clone())
                .unwrap();
            let (_, mut next) = prepared.into_ready().unwrap();
            assert!(next.real_clock_reads.get() > 0);
            assert_eq!(next.stopped.get(), None);
            assert_eq!(next.steps.get(), 0);
            assert_eq!(next.conflicts.get(), 0);
            expire_real_clock(&mut next);
            let remaining = next.polls_until_read.get();
            for _ in 0..remaining {
                assert_eq!(next.poll(), Ok(()));
            }
            assert_eq!(next.poll(), Err(StopReason::TimedOut));
        }
        assert_eq!(first.real_clock_reads.get(), 1);
        assert_eq!(first.polls_until_read.get(), REAL_CLOCK_POLL_INTERVAL - 1);
        let mut runtime = CheckControl::with_runtime(&limits, None);
        expire_real_clock(&mut runtime);
        assert_eq!(runtime.poll(), Err(StopReason::TimedOut));
        assert_eq!(runtime.real_clock_reads.get(), 1);
    }

    #[test]
    fn search_configuration_preserves_one_check_deadline_and_countdown() {
        let mut control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..CheckLimits::default()
        });
        control.poll().unwrap();
        expire_real_clock(&mut control);
        control
            .configure_search(ResourceLimits {
                steps: 1,
                conflicts: 1,
            })
            .unwrap();
        assert_eq!(control.polls_until_read.get(), REAL_CLOCK_POLL_INTERVAL - 1);
        assert_eq!(control.poll(), Ok(()));
        assert_eq!(control.real_clock_reads.get(), 1);
        assert_eq!(control.polls_until_read.get(), REAL_CLOCK_POLL_INTERVAL - 2);
    }

    fn unsampled_control() -> (CheckControl, CancellationToken, Arc<AtomicU8>) {
        let token = CancellationToken::new();
        let pressure = Arc::new(AtomicU8::new(0));
        let mut control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            cancellation: Some(token.clone()),
        });
        control.memory_signal = Some(Arc::clone(&pressure));
        control.poll().unwrap();
        (control, token, pressure)
    }

    #[test]
    fn cancellation_beats_each_other_cause_on_unsampled_polls() {
        for kind in [
            ResourceKind::Memory,
            ResourceKind::Steps,
            ResourceKind::Conflicts,
            ResourceKind::IdentityCapacity,
        ] {
            let (mut control, token, pressure) = unsampled_control();
            expire_real_clock(&mut control);
            token.cancel();
            pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
            assert_eq!(control.exhaust(kind), Err(StopReason::Cancelled));
            assert_eq!(control.real_clock_reads.get(), 1);
        }
    }

    #[test]
    fn memory_beats_each_counter_on_unsampled_polls() {
        for kind in [
            ResourceKind::Steps,
            ResourceKind::Conflicts,
            ResourceKind::IdentityCapacity,
        ] {
            let (control, _, pressure) = unsampled_control();
            pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
            assert_eq!(
                control.exhaust(kind),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            assert_eq!(control.real_clock_reads.get(), 2);
        }
    }

    #[test]
    fn resource_stop_stays_latched_after_pressure_clears_and_cancellation_arrives() {
        let (control, token, pressure) = unsampled_control();
        pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
        let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
        assert_eq!(control.poll(), Err(reason));
        pressure.store(0, Ordering::Relaxed);
        token.cancel();
        assert_eq!(control.poll(), Err(reason));
    }

    #[test]
    fn step_and_conflict_charges_poll_before_incrementing_counters() {
        for conflict in [false, true] {
            let (control, token, _) = unsampled_control();
            control
                .configure_search(ResourceLimits {
                    steps: 1,
                    conflicts: 1,
                })
                .unwrap();
            token.cancel();
            let result = if conflict {
                control.consume_conflict()
            } else {
                control.begin_step()
            };
            assert_eq!(result, Err(StopReason::Cancelled));
            assert_eq!(control.steps(), 0);
            assert_eq!(control.conflicts(), 0);
        }
    }

    #[test]
    fn capacity_exhaustion_is_seen_on_the_latching_poll() {
        let (control, _, _) = unsampled_control();
        assert_eq!(
            control.exhaust(ResourceKind::IdentityCapacity),
            Err(StopReason::ResourceExhausted(
                ResourceKind::IdentityCapacity
            ))
        );
        assert_eq!(control.real_clock_reads.get(), 2);
    }

    #[test]
    fn cancellation_after_skipped_expiry_is_observed_and_latched() {
        let (mut control, token, _) = unsampled_control();
        expire_real_clock(&mut control);
        assert_eq!(control.poll(), Ok(()));
        token.cancel();
        assert_eq!(control.poll(), Err(StopReason::Cancelled));
        assert_eq!(control.poll(), Err(StopReason::Cancelled));
    }

    #[test]
    fn expired_real_deadline_keeps_priority_over_memory_between_reads() {
        let (mut control, _, pressure) = unsampled_control();
        expire_real_clock(&mut control);
        pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
    }

    fn expired_real_deadline_keeps_priority_over_counter(kind: ResourceKind) {
        let (mut control, _, _) = unsampled_control();
        expire_real_clock(&mut control);
        assert_eq!(control.exhaust(kind), Err(StopReason::TimedOut));
    }

    #[test]
    fn expired_real_deadline_keeps_priority_over_steps_between_reads() {
        expired_real_deadline_keeps_priority_over_counter(ResourceKind::Steps);
    }

    #[test]
    fn expired_real_deadline_keeps_priority_over_conflicts_between_reads() {
        expired_real_deadline_keeps_priority_over_counter(ResourceKind::Conflicts);
    }

    #[test]
    fn expired_real_deadline_keeps_priority_over_identity_capacity_between_reads() {
        expired_real_deadline_keeps_priority_over_counter(ResourceKind::IdentityCapacity);
    }

    fn terminal_clock_reads_for_resource(kind: ResourceKind) {
        for timeout in [None, Some(Duration::MAX)] {
            for preceding_polls in [0, 1, 7, 8, 9] {
                let mut control = CheckControl::new(&CheckLimits {
                    timeout,
                    ..CheckLimits::default()
                });
                let pressure = Arc::new(AtomicU8::new(0));
                control.memory_signal = Some(Arc::clone(&pressure));
                for poll in 1..=preceding_polls {
                    assert_eq!(control.poll(), Ok(()));
                    let expected = timeout.map_or(0, |_| (poll - 1) / 8 + 1);
                    assert_eq!(real_clock_reads(&control), expected);
                }
                let before = real_clock_reads(&control);
                if kind == ResourceKind::Memory {
                    pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
                } else {
                    control.exhausted.set(Some(kind));
                }
                let reason = StopReason::ResourceExhausted(kind);
                assert_eq!(control.poll(), Err(reason));
                let after = before + usize::from(timeout.is_some());
                assert_eq!(real_clock_reads(&control), after);
                pressure.store(0, Ordering::Relaxed);
                for _ in 0..9 {
                    assert_eq!(control.poll(), Err(reason));
                    assert_eq!(real_clock_reads(&control), after);
                }
            }
        }
    }

    #[test]
    fn memory_stop_reads_clock_only_with_timeout_and_once_on_latching_poll() {
        terminal_clock_reads_for_resource(ResourceKind::Memory);
    }

    #[test]
    fn step_stop_reads_clock_only_with_timeout_and_once_on_latching_poll() {
        terminal_clock_reads_for_resource(ResourceKind::Steps);
    }

    #[test]
    fn conflict_stop_reads_clock_only_with_timeout_and_once_on_latching_poll() {
        terminal_clock_reads_for_resource(ResourceKind::Conflicts);
    }

    #[test]
    fn identity_capacity_stop_reads_clock_only_with_timeout_and_once_on_latching_poll() {
        terminal_clock_reads_for_resource(ResourceKind::IdentityCapacity);
    }

    #[test]
    fn resource_stop_does_not_repeat_a_test_clock_read() {
        for kind in [
            ResourceKind::Memory,
            ResourceKind::Steps,
            ResourceKind::Conflicts,
            ResourceKind::IdentityCapacity,
        ] {
            for timeout in [None, Some(Duration::MAX)] {
                let calls = Rc::new(Cell::new(0));
                let control = CheckControl::with_test_clock(
                    &CheckLimits {
                        timeout,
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
                for poll in 1..=9 {
                    assert_eq!(control.poll(), Ok(()));
                    assert_eq!(calls.get(), if timeout.is_some() { poll } else { 0 });
                }
                let reason = StopReason::ResourceExhausted(kind);
                assert_eq!(control.exhaust(kind), Err(reason));
                let expected = if timeout.is_some() { 10 } else { 0 };
                assert_eq!(calls.get(), expected);
                assert_eq!(control.poll(), Err(reason));
                assert_eq!(calls.get(), expected);
            }
        }
    }

    #[test]
    fn cancellation_and_sampled_expiry_do_not_add_terminal_clock_reads() {
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            cancellation: Some(token),
        });
        assert_eq!(
            cancelled.exhaust(ResourceKind::Steps),
            Err(StopReason::Cancelled)
        );
        assert_eq!(real_clock_reads(&cancelled), 0);
        assert_eq!(cancelled.poll(), Err(StopReason::Cancelled));
        assert_eq!(real_clock_reads(&cancelled), 0);
        let expired = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        });
        assert_eq!(
            expired.exhaust(ResourceKind::Steps),
            Err(StopReason::TimedOut)
        );
        assert_eq!(real_clock_reads(&expired), 1);
        assert_eq!(expired.poll(), Err(StopReason::TimedOut));
        assert_eq!(real_clock_reads(&expired), 1);
    }

    fn real_clock_reads(control: &CheckControl) -> usize {
        match &control.clock {
            Clock::Real(_) => control.real_clock_reads.get(),
            Clock::Test(_) => panic!("expected a real clock"),
        }
    }

    #[test]
    fn real_timeout_reads_first_poll_and_every_eight_polls() {
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::MAX),
            ..CheckLimits::default()
        });
        for poll in 1..=17 {
            assert_eq!(control.poll(), Ok(()));
            assert_eq!(real_clock_reads(&control), (poll - 1) / 8 + 1);
        }
    }

    #[test]
    fn real_timeout_expiring_between_reads_stops_within_eight_polls() {
        let timeout = Duration::from_secs(3600);
        let mut control = CheckControl::new(&CheckLimits {
            timeout: Some(timeout),
            ..CheckLimits::default()
        });
        assert_eq!(control.poll(), Ok(()));
        if let Clock::Real(start) = &mut control.clock {
            *start = Instant::now() - timeout;
        }
        for _ in 0..7 {
            assert_eq!(control.poll(), Ok(()));
            assert_eq!(real_clock_reads(&control), 1);
        }
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        assert_eq!(real_clock_reads(&control), 2);
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        assert_eq!(real_clock_reads(&control), 2);
    }

    #[test]
    fn expired_real_timeout_stops_on_first_poll() {
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        });
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        assert_eq!(real_clock_reads(&control), 1);
    }

    #[test]
    fn cloned_limits_and_new_checks_start_with_independent_clock_reads() {
        let limits = CheckLimits {
            timeout: Some(Duration::MAX),
            ..CheckLimits::default()
        };
        let original = CheckControl::new(&limits);
        original.poll().unwrap();
        for _ in 0..2 {
            let next = CheckControl::new(&limits.clone());
            assert_eq!(real_clock_reads(&next), 0);
            next.poll().unwrap();
            assert_eq!(real_clock_reads(&next), 1);
            original.poll().unwrap();
            assert_eq!(real_clock_reads(&original), 1);
        }
    }

    #[test]
    fn no_timeout_reads_no_real_clock_on_fast_or_cancellable_paths() {
        for cancellation in [None, Some(CancellationToken::new())] {
            let control = CheckControl::new(&CheckLimits {
                timeout: None,
                cancellation,
            });
            for _ in 0..129 {
                control.poll().unwrap();
            }
            assert_eq!(real_clock_reads(&control), 0);
        }
    }

    #[test]
    fn test_timeout_reads_every_poll_and_observes_exact_deadline() {
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(2)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let elapsed = calls.get();
                    calls.set(elapsed + 1);
                    Duration::from_secs(elapsed)
                }
            },
        );
        assert_eq!(control.poll(), Ok(()));
        assert_eq!(control.poll(), Ok(()));
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        assert_eq!(calls.get(), 3);
    }

    #[test]
    fn unsampled_polls_still_observe_cancellation_memory_and_exhaustion() {
        for (reason, expected_reads) in [
            (StopReason::Cancelled, 1),
            (StopReason::ResourceExhausted(ResourceKind::Memory), 2),
            (
                StopReason::ResourceExhausted(ResourceKind::IdentityCapacity),
                2,
            ),
        ] {
            let token = CancellationToken::new();
            let mut control = CheckControl::new(&CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: Some(token.clone()),
            });
            let pressure = Arc::new(AtomicU8::new(0));
            control.memory_signal = Some(Arc::clone(&pressure));
            control.poll().unwrap();
            match reason {
                StopReason::Cancelled => token.cancel(),
                StopReason::ResourceExhausted(ResourceKind::Memory) => {
                    pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
                }
                StopReason::ResourceExhausted(kind) => control.exhausted.set(Some(kind)),
                StopReason::TimedOut => unreachable!(),
            }
            assert_eq!(control.poll(), Err(reason));
            assert_eq!(real_clock_reads(&control), expected_reads);
        }
    }

    #[test]
    fn deferred_disposal_returns_before_drop_and_reclaims_once() {
        use std::sync::mpsc;

        struct Disposal {
            started: mpsc::Sender<()>,
            release: mpsc::Receiver<()>,
            finished: mpsc::Sender<()>,
        }

        impl Drop for Disposal {
            fn drop(&mut self) {
                let _ = self.started.send(());
                let _ = self.release.recv();
                let _ = self.finished.send(());
            }
        }

        let (started, observed_start) = mpsc::channel();
        let (release, released) = mpsc::channel();
        let (finished, observed_finish) = mpsc::channel();
        defer_drop(Disposal {
            started,
            release: released,
            finished,
        });
        observed_start.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(matches!(
            observed_finish.try_recv(),
            Err(mpsc::TryRecvError::Empty)
        ));
        release.send(()).unwrap();
        observed_finish
            .recv_timeout(Duration::from_secs(5))
            .unwrap();
        assert_eq!(
            observed_finish.recv_timeout(Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        );
    }

    #[test]
    fn deferred_disposal_reuses_one_worker_with_bounded_backpressure() {
        use std::sync::mpsc;

        struct Disposal(mpsc::Sender<std::thread::ThreadId>);
        impl Drop for Disposal {
            fn drop(&mut self) {
                self.0.send(std::thread::current().id()).unwrap();
            }
        }
        let (sent, received) = mpsc::channel();
        for _ in 0..32 {
            defer_drop(Disposal(sent.clone()));
        }
        drop(sent);
        let threads = received.iter().collect::<Vec<_>>();
        assert_eq!(threads.len(), 32);
        assert!(threads.iter().all(|id| *id == threads[0]));
        assert_ne!(threads[0], std::thread::current().id());
    }

    #[test]
    fn direct_poll_prioritizes_simultaneous_causes_and_latches_result() {
        let token = CancellationToken::new();
        let now = Rc::new(Cell::new(Duration::ZERO));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::ZERO),
                cancellation: Some(token.clone()),
            },
            {
                let now = Rc::clone(&now);
                move || now.get()
            },
        );
        control.exhausted.set(Some(ResourceKind::IdentityCapacity));
        token.cancel();
        assert_eq!(control.poll(), Err(StopReason::Cancelled));
        assert_eq!(control.poll(), Err(StopReason::Cancelled));

        let timed = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::ZERO),
                cancellation: None,
            },
            || Duration::ZERO,
        );
        timed.exhausted.set(Some(ResourceKind::Steps));
        assert_eq!(timed.poll(), Err(StopReason::TimedOut));
    }

    #[test]
    fn large_timeout_and_exact_zero_one_event_allowances() {
        let now = Rc::new(Cell::new(Duration::ZERO));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                ..CheckLimits::default()
            },
            {
                let now = Rc::clone(&now);
                move || now.get()
            },
        );
        assert_eq!(control.poll(), Ok(()));
        control
            .configure_search(ResourceLimits {
                steps: 1,
                conflicts: 0,
            })
            .unwrap();
        assert_eq!(control.begin_step(), Ok(()));
        assert_eq!(control.steps(), 1);
        assert_eq!(
            control.consume_conflict(),
            Err(StopReason::ResourceExhausted(ResourceKind::Conflicts))
        );
        assert_eq!(control.conflicts(), 0);
        assert_eq!(
            control.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Conflicts))
        );
    }

    #[test]
    fn poll_never_charges_search_events() {
        let control = CheckControl::new(&CheckLimits::default());
        control
            .configure_search(ResourceLimits {
                steps: 0,
                conflicts: 1,
            })
            .unwrap();
        for _ in 0..10 {
            control.poll().unwrap();
        }
        assert_eq!(control.steps(), 0);
        assert_eq!(control.consume_conflict(), Ok(()));
        assert_eq!(control.conflicts(), 1);
        assert_eq!(
            control.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
    }

    #[test]
    fn rejected_reconfiguration_keeps_consumed_allowances() {
        let control = CheckControl::new(&CheckLimits::default());
        let limits = ResourceLimits {
            steps: 2,
            conflicts: 2,
        };
        control.configure_search(limits).unwrap();
        control.begin_step().unwrap();
        control.consume_conflict().unwrap();
        assert_eq!(
            control.configure_search(ResourceLimits {
                steps: usize::MAX,
                conflicts: usize::MAX,
            }),
            Err(ControlError::SearchAlreadyConfigured)
        );
        assert_eq!((control.steps(), control.conflicts()), (1, 1));
        control.begin_step().unwrap();
        assert_eq!(
            control.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Steps))
        );
    }

    #[test]
    fn origin_control_measures_the_timeout_from_the_checks_start() {
        fn shared<T: Send + Sync>(origin: T) -> T {
            origin
        }
        let mut control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..CheckLimits::default()
        });
        let origin = shared(control.origin().unwrap());
        let running = CheckControl::with_origin(&origin, CancellationToken::new());
        assert_eq!(running.poll(), Ok(()));
        expire_real_clock(&mut control);
        let origin = control.origin().unwrap();
        let late = CheckControl::with_origin(&origin, CancellationToken::new());
        assert_eq!(late.poll(), Err(StopReason::TimedOut));
        assert_eq!(real_clock_reads(&late), 1);
    }

    #[test]
    fn origin_control_observes_its_own_token_and_the_checks_memory_signal() {
        let (control, token, pressure) = unsampled_control();
        let origin = control.origin().unwrap();
        let own = CancellationToken::new();
        let view = CheckControl::with_origin(&origin, own.clone());
        token.cancel();
        assert_eq!(view.poll(), Ok(()));
        own.cancel();
        assert_eq!(view.poll(), Err(StopReason::Cancelled));
        let unstopped = CheckControl::with_origin(&origin, CancellationToken::new());
        pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
        assert_eq!(
            unstopped.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }

    #[test]
    fn test_clock_has_no_origin() {
        let control = CheckControl::with_test_clock(&CheckLimits::default(), || Duration::ZERO);
        assert!(control.origin().is_none());
    }
}
