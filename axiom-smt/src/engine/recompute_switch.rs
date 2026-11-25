//! Test-only switch over the retained engine's test-only recomputations: the
//! full semantic reference walk beside the cached semantic traversal, the
//! differential readiness seal, the replay plan recomputation, the census
//! re-capture with per-record ancestry comparison in the inductive seal, the
//! admission reference walk beside the borrowed raw admission, the arithmetic
//! conflict's independent Farkas cross-check (beside its certificate, or alone
//! on the uncertified route), and the simplex table's numerator-size scan after
//! each pivot.
//! Setting the environment variable turns all references off so a measurement of
//! the test build does not carry them; a test holding the guard overrides the
//! switch on its own thread only.

use std::cell::Cell;
use std::sync::OnceLock;

const SKIP: &str = "AXIOM_SMT_SKIP_TEST_RECOMPUTES";

static ENV_SKIP: OnceLock<bool> = OnceLock::new();

thread_local! {
    static OVERRIDE: Cell<Option<bool>> = const { Cell::new(None) };
}

fn off() -> bool {
    match OVERRIDE.with(|current| current.get()) {
        Some(off) => off,
        None => *ENV_SKIP.get_or_init(|| std::env::var_os(SKIP).is_some()),
    }
}

/// A held thread-local override of the environment switch.
pub(crate) struct Override(Option<bool>);

impl Drop for Override {
    fn drop(&mut self) {
        OVERRIDE.with(|current| current.set(self.0));
    }
}

/// Sets the switch on this thread only until the guard drops, so other
/// threads keep the environment value.
pub(crate) fn set_off_for_test(off: bool) -> Override {
    Override(OVERRIDE.with(|current| current.replace(Some(off))))
}

thread_local! {
    static COUNTS: Cell<[u64; 18]> = const { Cell::new([0; 18]) };
}

const REFERENCE_WALK: usize = 0;
const DIFFERENTIAL_SEAL: usize = 1;
const PLAN: usize = 2;
const CENSUS: usize = 3;
const ADMISSION_REFERENCE: usize = 4;
const STRUCTURAL_AUDIT: usize = 5;
const PLAN_INPUTS: usize = 6;
const READINESS_CONSUMPTION: usize = 7;

/// Whether the gated recomputation at `index` runs now; it counts the run.
fn gate(index: usize) -> bool {
    let run = !off();
    if run {
        COUNTS.with(|counts| {
            let mut value = counts.get();
            value[index] += 1;
            counts.set(value);
        });
    }
    run
}

pub(crate) fn gate_reference_walk() -> bool {
    gate(REFERENCE_WALK)
}

pub(crate) fn gate_differential_seal() -> bool {
    gate(DIFFERENTIAL_SEAL)
}

pub(crate) fn gate_plan() -> bool {
    gate(PLAN)
}

pub(crate) fn gate_census() -> bool {
    gate(CENSUS)
}

pub(crate) fn reference_walks() -> u64 {
    COUNTS.with(|counts| counts.get()[REFERENCE_WALK])
}

pub(crate) fn differential_seals() -> u64 {
    COUNTS.with(|counts| counts.get()[DIFFERENTIAL_SEAL])
}

pub(crate) fn plan_recomputes() -> u64 {
    COUNTS.with(|counts| counts.get()[PLAN])
}

pub(crate) fn census_recaptures() -> u64 {
    COUNTS.with(|counts| counts.get()[CENSUS])
}

#[cfg(test)]
thread_local! {
    static SNAPSHOT_COUNT: Cell<u64> = const { Cell::new(0) };
}

/// Non-counting query: whether the reference walk's pre-cached snapshot is
/// taken now, without touching the walk counter.
#[cfg(test)]
pub(crate) fn reference_walk_enabled() -> bool {
    !off()
}

/// Counts a pre-cached snapshot taken to feed the reference walk.
#[cfg(test)]
pub(crate) fn snapshot_taken() {
    SNAPSHOT_COUNT.with(|count| count.set(count.get() + 1));
}

/// Pre-cached snapshots taken on this thread so far.
#[cfg(test)]
pub(crate) fn snapshots_taken() -> u64 {
    SNAPSHOT_COUNT.with(|count| count.get())
}

pub(crate) fn gate_structural_audit() -> bool {
    gate(STRUCTURAL_AUDIT)
}

pub(crate) fn structural_audits() -> u64 {
    COUNTS.with(|counts| counts.get()[STRUCTURAL_AUDIT])
}

pub(crate) fn gate_plan_inputs() -> bool {
    gate(PLAN_INPUTS)
}

pub(crate) fn plan_inputs() -> u64 {
    COUNTS.with(|counts| counts.get()[PLAN_INPUTS])
}

pub(crate) fn gate_readiness_consumption() -> bool {
    gate(READINESS_CONSUMPTION)
}

pub(crate) fn readiness_consumptions() -> u64 {
    COUNTS.with(|counts| counts.get()[READINESS_CONSUMPTION])
}

const PREVIEW_HANDOFF: usize = 8;
pub(crate) fn gate_preview_handoff() -> bool {
    gate(PREVIEW_HANDOFF)
}
pub(crate) fn preview_handoffs() -> u64 {
    COUNTS.with(|counts| counts.get()[PREVIEW_HANDOFF])
}

const REPLAY_RECORDS: usize = 9;
pub(crate) fn gate_replay_records() -> bool {
    gate(REPLAY_RECORDS)
}
pub(crate) fn replay_records() -> u64 {
    COUNTS.with(|counts| counts.get()[REPLAY_RECORDS])
}

const INTRODUCTION_INDEX: usize = 10;
pub(crate) fn gate_introduction_index() -> bool {
    gate(INTRODUCTION_INDEX)
}
pub(crate) fn introduction_indexes() -> u64 {
    COUNTS.with(|counts| counts.get()[INTRODUCTION_INDEX])
}

const QUERY_DAG: usize = 11;
pub(crate) fn gate_query_dag() -> bool {
    gate(QUERY_DAG)
}
pub(crate) fn query_dags() -> u64 {
    COUNTS.with(|counts| counts.get()[QUERY_DAG])
}

const DETACH_COMPARISON: usize = 12;
pub(crate) fn gate_detach_comparison() -> bool {
    gate(DETACH_COMPARISON)
}
pub(crate) fn detach_comparisons() -> u64 {
    COUNTS.with(|counts| counts.get()[DETACH_COMPARISON])
}

const ARTIFACT_LOOKUP: usize = 13;
pub(crate) fn gate_artifact_lookup() -> bool {
    gate(ARTIFACT_LOOKUP)
}
pub(crate) fn artifact_lookups() -> u64 {
    COUNTS.with(|counts| counts.get()[ARTIFACT_LOOKUP])
}

const ASSERTION_MEMBERSHIP: usize = 14;
pub(crate) fn gate_assertion_membership() -> bool {
    gate(ASSERTION_MEMBERSHIP)
}
pub(crate) fn assertion_memberships() -> u64 {
    COUNTS.with(|counts| counts.get()[ASSERTION_MEMBERSHIP])
}

pub(crate) fn gate_admission_reference() -> bool {
    gate(ADMISSION_REFERENCE)
}
pub(crate) fn admission_references() -> u64 {
    COUNTS.with(|counts| counts.get()[ADMISSION_REFERENCE])
}

const NORMALIZATION_MEMBERSHIP: usize = 15;
pub(crate) fn gate_normalization_membership() -> bool {
    gate(NORMALIZATION_MEMBERSHIP)
}
pub(crate) fn normalization_memberships() -> u64 {
    COUNTS.with(|counts| counts.get()[NORMALIZATION_MEMBERSHIP])
}

const FARKAS_RECHECK: usize = 16;
pub(crate) fn gate_farkas_recheck() -> bool {
    gate(FARKAS_RECHECK)
}
pub(crate) fn farkas_rechecks() -> u64 {
    COUNTS.with(|counts| counts.get()[FARKAS_RECHECK])
}

const NUMERATOR_SCAN: usize = 17;
pub(crate) fn gate_numerator_scan() -> bool {
    gate(NUMERATOR_SCAN)
}
pub(crate) fn numerator_scans() -> u64 {
    COUNTS.with(|counts| counts.get()[NUMERATOR_SCAN])
}
