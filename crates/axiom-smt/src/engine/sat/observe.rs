use super::certificate::ConsumptionSink;
#[cfg(feature = "two-worker")]
use super::{ReasonKind, Solver};
use crate::engine::artifact::ArtifactId;
use crate::engine::lit::Lit;
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx};
use std::cell::{Cell, RefCell};

#[derive(Clone, Debug)]
pub(crate) enum Event {
    Assigned,
    Consumed(ArtifactId),
    AnalysisStarted,
    ReasonConsumed,
}

thread_local! {
    static EVENTS: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

pub(crate) fn record(event: impl FnOnce() -> Event) {
    EVENTS.with(|events| {
        if let Some(events) = events.borrow_mut().as_mut() {
            events.push(event());
        }
    });
}

/// Theory conflicts and explanations counted by the branch that stores their clause.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct TheoryBranches {
    /// Conflicts at level 0 or longer than `CACHE_THEORY_CLAUSE`, analyzed without a learned clause.
    pub(crate) long_conflicts: usize,
    /// Short conflicts with two literals on the conflict level, swapped to the watches and learned.
    pub(crate) swapped_conflicts: usize,
    /// Short conflicts with one literal on the conflict level.
    pub(crate) other_conflicts: usize,
    /// Explanations stored as watched learned clauses.
    pub(crate) cached_explanations: usize,
    /// Explanations stored as unwatched reasons.
    pub(crate) uncached_explanations: usize,
}

thread_local! {
    static THEORY_BRANCHES: Cell<TheoryBranches> = const {
        Cell::new(TheoryBranches {
            long_conflicts: 0,
            swapped_conflicts: 0,
            other_conflicts: 0,
            cached_explanations: 0,
            uncached_explanations: 0,
        })
    };
}

pub(super) fn theory_branch(branch: fn(&mut TheoryBranches) -> &mut usize) {
    THEORY_BRANCHES.with(|cell| {
        let mut branches = cell.get();
        *branch(&mut branches) += 1;
        cell.set(branches);
    });
}

/// Returns this thread's branch counts since the last call and resets them.
pub(crate) fn take_theory_branches_for_test() -> TheoryBranches {
    THEORY_BRANCHES.with(Cell::take)
}

/// Repeated theory clause checks by outcome, and `explain_var` calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RepeatedChecks {
    /// Calls of `explain_var`.
    pub(crate) explained: usize,
    /// Submissions left out because the check before them accepted the same literals.
    pub(crate) skipped: usize,
    /// Second checks kept because selector guards were added or duplicates removed.
    pub(crate) kept: usize,
}

thread_local! {
    static REPEATED_CHECKS: Cell<RepeatedChecks> = const {
        Cell::new(RepeatedChecks {
            explained: 0,
            skipped: 0,
            kept: 0,
        })
    };
    static ACCEPTED_THEORY_CLAUSE: RefCell<Option<Vec<Lit>>> = const { RefCell::new(None) };
}

fn repeated_check(count: fn(&mut RepeatedChecks) -> &mut usize) {
    REPEATED_CHECKS.with(|cell| {
        let mut checks = cell.get();
        *count(&mut checks) += 1;
        cell.set(checks);
    });
}

pub(super) fn explained_var() {
    repeated_check(|checks| &mut checks.explained);
}

/// Notes the literals, in submission order, of the theory clause a check has just accepted.
pub(super) fn theory_clause_accepted(clause: &[Lit]) {
    ACCEPTED_THEORY_CLAUSE.with(|accepted| *accepted.borrow_mut() = Some(clause.to_vec()));
}

/// Counts a theory clause check left out as a repeat. Under a checking sink, the check before it
/// must have accepted the same literals, sorted with duplicates kept. `last` consumes that acceptance,
/// so no later repeat can lean on it.
pub(super) fn repeated_theory_check_skipped<C: ConsumptionSink>(clause: &[Lit], last: bool) {
    if C::CHECK_TRANSIENT {
        let accepted = ACCEPTED_THEORY_CLAUSE.with(|accepted| {
            let mut accepted = accepted.borrow_mut();
            if last {
                accepted.take()
            } else {
                accepted.clone()
            }
        });
        let mut accepted = accepted.expect("a check accepted the repeated theory clause");
        let mut repeated = clause.to_vec();
        accepted.sort_unstable();
        repeated.sort_unstable();
        assert_eq!(
            repeated, accepted,
            "a skipped theory clause check has other literals than the accepted one"
        );
    }
    repeated_check(|checks| &mut checks.skipped);
}

pub(super) fn repeated_theory_check_kept() {
    repeated_check(|checks| &mut checks.kept);
}

/// Returns this thread's repeated check counts since the last call and resets them.
pub(crate) fn take_repeated_checks_for_test() -> RepeatedChecks {
    REPEATED_CHECKS.with(Cell::take)
}

pub(crate) struct Observation;

impl Observation {
    pub(crate) fn start() -> Self {
        EVENTS.with(|events| {
            assert!(events.borrow().is_none());
            *events.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub(crate) fn take(&self) -> Vec<Event> {
        EVENTS.with(|events| std::mem::take(events.borrow_mut().as_mut().unwrap()))
    }
}

impl Drop for Observation {
    fn drop(&mut self) {
        EVENTS.with(|events| *events.borrow_mut() = None);
    }
}

#[cfg(feature = "two-worker")]
#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn root_reason_kinds_for_test(&self) -> Vec<(&'static str, Lit)> {
        self.trail
            .iter()
            .filter(|lit| self.level(**lit) == 0)
            .map(|&lit| {
                let kind = match self.reasons[lit.var().index()].kind() {
                    ReasonKind::Decision => "decision",
                    ReasonKind::Unit => "unit",
                    ReasonKind::Theory => "theory",
                    ReasonKind::Binary(_) => "binary",
                    ReasonKind::Clause(_) => "clause",
                };
                (kind, lit)
            })
            .collect()
    }
}

/// A test theory reporting one configured conflict, lemma, or explanation.
#[derive(Default)]
pub(crate) struct WireTheory {
    pub(crate) explanation: Option<(Lit, Vec<Lit>)>,
    pub(crate) fire_conflict: Option<Vec<Lit>>,
    pub(crate) fire_lemma: Option<Vec<Lit>>,
}

impl Theory for WireTheory {
    type IncompleteReason = std::convert::Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, _lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if let Some(lemma) = self.fire_lemma.take() {
            ctx.add_lemma(&lemma);
        }
        if let Some(conflict) = self.fire_conflict.take() {
            ctx.conflict(&conflict);
        }
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        if let Some((trigger, explanation)) = &self.explanation {
            if *trigger == lit {
                out.extend_from_slice(explanation);
            }
        }
    }
}
