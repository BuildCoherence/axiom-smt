//! Anytime minimization of the first unsat core under a reproducible conflict budget.
//!
//! A second entry beside `extract`: the selector encoder is built once, the first core is
//! solved under all selectors, and every delete probe is another solve on that one encoder
//! with a subset of the selectors. A probe also assumes the probed
//! name's negation when the name was encoded as one clause, so a SAT probe looks only for a
//! model that falsifies that name. Nothing is encoded twice. Whatever the pass has when its
//! budget ends is the answer, and it is never larger than the first core.
//!
//! Work is counted in conflicts, the unit the SAT core already reports, as a multiple of what
//! the first core's solve took; the anchor solve is the reference and is not charged. Under
//! [`Schedule::Total`] the multiple bounds all probing together; under
//! [`Schedule::UntilDeadline`] it caps each solve (at least one polling interval) and probing
//! goes on until the pass's deadline. Every solve is capped in conflicts and the walk's order
//! is fixed, so every run makes the same sequence of probes with the same outcomes; a deadline,
//! a stop or a memory refusal decides only how far along that sequence a run gets.

use super::*;
use crate::check_control::ResourceKind;
use std::cell::Cell;

/// The SAT core's conflict-polling interval (sat/mod.rs `POLL_CONFLICTS`). A per-probe cap is
/// expressed in polls at this granularity: the stop closure cannot read the solver's own
/// conflict counter, which would borrow the very solver the solve holds, so the cap is
/// enforced by the number of polls rather than the exact conflict count.
const PROBE_POLL_INTERVAL: u64 = 1_000;

/// How the pass spends its probe work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Schedule {
    /// The delete probes share one budget of `multiple` times the anchor's conflicts.
    Total,
    /// Each solve is capped at `multiple` times the anchor's conflicts (at least one polling
    /// interval), and probing goes on until the deadline: names whose probe reached its cap are
    /// walked again at twice the cap until every name is decided.
    UntilDeadline,
}

/// The pass's probe work: the reference is `absolute` conflicts when given, otherwise `multiple`
/// times the anchor's conflicts, and `schedule` says how it bounds the probes.
struct Work {
    absolute: Option<u64>,
    multiple: u64,
    schedule: Schedule,
}

/// Status of one shrink run.
#[derive(Debug)]
pub(crate) enum ShrinkStatus {
    Unsat,
    Sat,
    Unknown,
    Stopped(StopReason),
}

/// The pass's answer: the last solve-refuted core in source order, with its counts.
#[derive(Debug)]
pub(crate) struct ShrinkAnswer {
    pub status: ShrinkStatus,
    /// Names in the first core (source order).
    pub first: Vec<AssertionId>,
    /// The best core found, in source order. Empty unless the anchor was unsat.
    pub core: Vec<AssertionId>,
    pub probes_unsat: usize,
    pub probes_sat: usize,
    pub probes_undecided: usize,
    /// Conflicts of the anchor (first core) solve.
    pub anchor_work: u64,
    /// Conflicts spent by the delete probes.
    pub work: u64,
    /// The multiple the caller supplied (0 for an absolute-budget test run).
    pub multiple: u64,
}

/// The closed world of `active`: each named selector is true inside the set, false outside.
fn closed_world(encoder: &Encoder<'_, SelectorSink>, active: &[AssertionId]) -> Vec<Lit> {
    encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(id, selector)| {
            if active.contains(&id) {
                selector
            } else {
                !selector
            }
        })
        .collect()
}

fn no_core(status: ShrinkStatus, multiple: u64) -> ShrinkAnswer {
    ShrinkAnswer {
        status,
        first: Vec::new(),
        core: Vec::new(),
        probes_unsat: 0,
        probes_sat: 0,
        probes_undecided: 0,
        anchor_work: 0,
        work: 0,
        multiple,
    }
}

/// The anchor's non-unsat outcome, mapped to an empty-core answer. The anchor's unsat is
/// matched in `shrink_budgeted` before this is called, and neither `prepare` nor
/// `encode_failure` yields an unsat, so the unsat arm is unreachable and is folded into the
/// empty-core answer rather than spelled out.
fn from_core_answer(answer: CoreAnswer, multiple: u64) -> ShrinkAnswer {
    let status = match answer {
        CoreAnswer::Unsat(_) => ShrinkStatus::Unknown,
        CoreAnswer::Sat => ShrinkStatus::Sat,
        CoreAnswer::Unknown => ShrinkStatus::Unknown,
        CoreAnswer::Stopped(reason) => ShrinkStatus::Stopped(reason),
    };
    no_core(status, multiple)
}

/// What the pass may spend besides its conflict budget: time to a deadline that it reads itself,
/// and memory for its selector solver's clause store.
pub(crate) struct PassLimits<'a> {
    /// True once the pass's deadline has passed. Read before every solve and at every poll of a
    /// solve, so the pass returns at the first of these after its deadline; the check control
    /// reads its own clock only on every eighth poll.
    pub past_deadline: &'a dyn Fn() -> bool,
    /// The most the clause store may come to hold when it next grows, in bytes.
    pub memory_bytes: usize,
}

fn never() -> bool {
    false
}

impl PassLimits<'static> {
    /// No deadline of the pass's own and no memory bound: the check control alone stops it.
    pub(crate) fn unbounded() -> Self {
        PassLimits {
            past_deadline: &never,
            memory_bytes: usize::MAX,
        }
    }
}

/// Bytes held while the clause store next grows: the store and the buffer twice its size that
/// the growth allocates before releasing it.
pub(super) fn growth_peak(held: usize) -> usize {
    held.saturating_mul(3)
}

/// Charges the solve about to start: refuses it unless the clause store's next growth fits the
/// bound, so the pass stops on a memory refusal before that allocation, never by an abort. A
/// stop already observed comes first, so it is never reported as a memory refusal.
pub(super) fn charge_memory(
    encoder: &Encoder<'_, SelectorSink>,
    control: &CheckControl,
    limits: &PassLimits<'_>,
) -> Result<(), StopReason> {
    control.poll()?;
    if growth_peak(encoder.solver.clause_store_bytes()) > limits.memory_bytes {
        return control.exhaust(ResourceKind::Memory);
    }
    Ok(())
}

/// One solve of the pass on its selector solver, the anchor or a probe: charged for memory
/// before it starts, stopped at the first solver poll after the pass's deadline, and capped at
/// `poll_cap` solver polls when one is given. The stop closure counts its own polls, because it
/// cannot read the solver's conflict counter (that would borrow the solver the solve is running
/// on). A solve that ends past the deadline answers Stopped whatever the solver returned, so a
/// stop is never read as a core. The flag is true when the poll cap ended the solve.
fn guarded_solve(
    snapshot: &QuerySnapshot,
    encoder: &mut Encoder<'_, SelectorSink>,
    control: &CheckControl,
    limits: &PassLimits<'_>,
    assumptions: &[Lit],
    poll_cap: Option<u64>,
) -> (CoreAnswer, bool) {
    if let Err(reason) = charge_memory(encoder, control, limits) {
        return (CoreAnswer::Stopped(reason), false);
    }
    if (limits.past_deadline)() {
        return (CoreAnswer::Stopped(StopReason::TimedOut), false);
    }
    if !ready(snapshot, encoder) {
        return (CoreAnswer::Unknown, false);
    }
    let polls_left = Cell::new(poll_cap.map_or(usize::MAX, |cap| cap as usize));
    let capped = Cell::new(false);
    let result = encoder.solver.solve(assumptions, &mut || {
        control.poll().is_err() || (limits.past_deadline)() || {
            let left = polls_left.get();
            if left <= 1 {
                capped.set(true);
                true
            } else {
                polls_left.set(left - 1);
                false
            }
        }
    });
    if (limits.past_deadline)() {
        return (CoreAnswer::Stopped(StopReason::TimedOut), false);
    }
    (
        finish_search(snapshot, encoder, control, assumptions, result),
        capped.get(),
    )
}

/// The whole pass, in one function scope so the selector encoder (which borrows the built
/// `Dag`) stays alive through every delete probe.
fn shrink_budgeted(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    limits: &PassLimits<'_>,
    work: Work,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    let Work {
        absolute,
        multiple,
        schedule,
    } = work;
    #[allow(clippy::disallowed_methods, reason = "R B266")]
    let mut mark = Instant::now();
    let dag = match Dag::build(snapshot, control) {
        Ok(dag) => dag,
        Err(reason) => return from_core_answer(CoreAnswer::Stopped(reason), multiple),
    };
    stats.dag_time = lap(&mut mark);
    stats.dag_nodes = dag.len() as u64;
    let mut encoder = match prepare_recording(snapshot, &dag, named, control, true) {
        Ok(encoder) => encoder,
        Err(answer) => return from_core_answer(answer, multiple),
    };
    let negated = negations(&mut encoder);
    stats.encode_time = lap(&mut mark);
    stats.learned_equalities = match encoder.assert_implied_equalities() {
        Ok(count) => count as u64,
        Err(reason) => return from_core_answer(encode_failure(reason), multiple),
    };
    stats.eq_learn_time = lap(&mut mark);
    // Anchor: all selectors true, exactly as `extract` assumes them. It sets the first core
    // and the reference work; the anchor itself is not charged against the budget.
    let anchor_start = encoder.solver.stats().conflicts;
    let anchor_assumptions: Vec<Lit> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, selector)| selector)
        .collect();
    let (anchor, _) = guarded_solve(
        snapshot,
        &mut encoder,
        control,
        limits,
        &anchor_assumptions,
        None,
    );
    let anchor_work = encoder.solver.stats().conflicts - anchor_start;
    let first = match anchor {
        CoreAnswer::Unsat(core) => core,
        other => {
            stats.search_time = lap(&mut mark);
            encoder.record_sizes(stats);
            return from_core_answer(other, multiple);
        }
    };
    // A multiple of the anchor's conflict work. Under `Total` an anchor that did no conflict
    // work (a propagation-decided anchor) gets no probing budget, and a multiple of zero
    // likewise requests none.
    let reference = match absolute {
        Some(budget) => budget,
        None => multiple.saturating_mul(anchor_work),
    };
    // Under `UntilDeadline` the reference caps each solve instead, and only the deadline or the
    // check control ends the pass. An absolute first cap is taken as given.
    let (budget, mut cap) = match (schedule, absolute) {
        (Schedule::Total, _) => (reference, u64::MAX),
        (Schedule::UntilDeadline, Some(_)) => (u64::MAX, reference),
        (Schedule::UntilDeadline, None) => (u64::MAX, reference.max(PROBE_POLL_INTERVAL)),
    };

    let mut current = first.clone();
    let mut spent = 0u64;
    let mut stop_reason: Option<StopReason> = None;
    let mut probes_unsat = 0usize;
    let mut probes_sat = 0usize;
    let mut probes_undecided = 0usize;
    if !current.is_empty() {
        // Delete: walk the first core's names in source order. A probe solves under the core
        // without the name: UNSAT hands back the failed assumptions as the new core (one probe
        // can drop several names; names already dropped are not probed), SAT marks the name
        // needed (it is never probed again), and an undecided (Unknown) probe keeps the name
        // and the walk goes on. A name whose negation is a cube of literals is probed with that
        // cube assumed as well, so a SAT probe need only find a model falsifying the name.
        // Under `UntilDeadline` the names whose probe reached its cap are walked again at twice
        // the cap.
        let mut pending = first.clone();
        loop {
            let mut capped = Vec::new();
            for &name in &pending {
                if spent >= budget || stop_reason.is_some() {
                    break;
                }
                if !current.contains(&name) {
                    continue;
                }
                let poll_cap = (budget - spent).min(cap) / PROBE_POLL_INTERVAL + 1;
                let before = encoder.solver.stats().conflicts;
                let active: Vec<_> = current.iter().copied().filter(|&id| id != name).collect();
                let negation = negated.get(&name).map_or(&[][..], Vec::as_slice);
                let mut assumptions = closed_world(&encoder, &active);
                assumptions.extend_from_slice(negation);
                let (answer, reached_cap) = guarded_solve(
                    snapshot,
                    &mut encoder,
                    control,
                    limits,
                    &assumptions,
                    Some(poll_cap),
                );
                spent += encoder.solver.stats().conflicts - before;
                match answer {
                    CoreAnswer::Unsat(failed) => {
                        probes_unsat += 1;
                        // A refutation that used the negation shows that the other names imply
                        // the name, so only the name is dropped; one that did not is a core.
                        let used_negation = encoder
                            .solver
                            .failed_assumptions()
                            .iter()
                            .any(|lit| negation.contains(lit));
                        if used_negation {
                            current.retain(|&id| id != name);
                        } else {
                            current = failed;
                        }
                    }
                    CoreAnswer::Sat => probes_sat += 1,
                    CoreAnswer::Unknown => {
                        probes_undecided += 1;
                        if reached_cap {
                            capped.push(name);
                        }
                    }
                    CoreAnswer::Stopped(reason) => {
                        probes_undecided += 1;
                        stop_reason = Some(reason);
                        break;
                    }
                }
            }
            if schedule == Schedule::Total || capped.is_empty() || stop_reason.is_some() {
                break;
            }
            pending = capped;
            cap = cap.saturating_mul(2);
        }
    }
    // Finalize: the best core found so far, in the first core's source order. `ordered` holds
    // the named selectors in source order, so filtering it (not the caller's `named`) keeps
    // the order the doc promises, whatever order `named` arrived in.
    let final_set: FxHashSet<_> = current.iter().copied().collect();
    let core: Vec<AssertionId> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(id, _)| id)
        .filter(|id| final_set.contains(id))
        .collect();
    let status = match stop_reason {
        Some(reason) => ShrinkStatus::Stopped(reason),
        None => ShrinkStatus::Unsat,
    };
    stats.search_time = lap(&mut mark);
    encoder.record_sizes(stats);
    ShrinkAnswer {
        status,
        first,
        core,
        probes_unsat,
        probes_sat,
        probes_undecided,
        anchor_work,
        work: spent,
        multiple,
    }
}

pub(crate) fn shrink(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    multiple: u64,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    shrink_guarded(
        snapshot,
        named,
        control,
        multiple,
        &PassLimits::unbounded(),
        stats,
    )
}

/// The pass under its own deadline and memory bound as well as the check control.
pub(crate) fn shrink_guarded(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    multiple: u64,
    limits: &PassLimits<'_>,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    shrink_budgeted(
        snapshot,
        named,
        control,
        limits,
        Work {
            absolute: None,
            multiple,
            schedule: Schedule::Total,
        },
        stats,
    )
}

/// The pass under [`Schedule::UntilDeadline`]: each solve capped at `multiple` times the
/// anchor's conflicts, probing until the deadline or until every name is decided.
pub(crate) fn shrink_until_deadline(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    multiple: u64,
    limits: &PassLimits<'_>,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    shrink_budgeted(
        snapshot,
        named,
        control,
        limits,
        Work {
            absolute: None,
            multiple,
            schedule: Schedule::UntilDeadline,
        },
        stats,
    )
}

/// Test hook: run the pass with an absolute conflict budget instead of a multiple.
#[cfg(test)]
pub(crate) fn shrink_with_budget(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    budget: u64,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    shrink_budgeted(
        snapshot,
        named,
        control,
        &PassLimits::unbounded(),
        Work {
            absolute: Some(budget),
            multiple: 0,
            schedule: Schedule::Total,
        },
        stats,
    )
}

/// Test hook: run [`Schedule::UntilDeadline`] with exactly `cap` (positive) as the first cap per
/// solve.
#[cfg(test)]
pub(crate) fn shrink_until_deadline_with_cap(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    cap: u64,
    limits: &PassLimits<'_>,
    stats: &mut EngineStats,
) -> ShrinkAnswer {
    shrink_budgeted(
        snapshot,
        named,
        control,
        limits,
        Work {
            absolute: Some(cap),
            multiple: 0,
            schedule: Schedule::UntilDeadline,
        },
        stats,
    )
}
