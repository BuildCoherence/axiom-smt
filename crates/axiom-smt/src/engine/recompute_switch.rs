//! Test-only switch over the test build's independent recomputations: the reference walk beside
//! the cached first occurrence of a term, the arithmetic conflict's independent Farkas
//! cross-check (beside its certificate, or alone on the uncertified route), and the simplex
//! table's numerator-size scan after each pivot.
//! Setting the environment variable turns all of them off so a measurement of the test build
//! does not carry them; a test holding the guard overrides the switch on its own thread only.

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
    static COUNTS: Cell<[u64; 3]> = const { Cell::new([0; 3]) };
}

const REFERENCE_WALK: usize = 0;
const FARKAS_RECHECK: usize = 1;
const NUMERATOR_SCAN: usize = 2;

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

pub(crate) fn reference_walks() -> u64 {
    COUNTS.with(|counts| counts.get()[REFERENCE_WALK])
}

pub(crate) fn gate_farkas_recheck() -> bool {
    gate(FARKAS_RECHECK)
}

pub(crate) fn farkas_rechecks() -> u64 {
    COUNTS.with(|counts| counts.get()[FARKAS_RECHECK])
}

pub(crate) fn gate_numerator_scan() -> bool {
    gate(NUMERATOR_SCAN)
}

pub(crate) fn numerator_scans() -> u64 {
    COUNTS.with(|counts| counts.get()[NUMERATOR_SCAN])
}
