//! Opt-in hash of the CDCL search trace, so two builds can be compared file by file without a
//! timed run: decisions, learned clauses, theory lemmas and restarts of every SAT core instance
//! in the process, mixed in event order up to a conflict budget and written to a caller-named
//! file. While no trace is recording, each hook costs one relaxed atomic load.

use super::hash::FxHasher;
use super::lit::Lit;
use std::fs::File;
use std::hash::Hasher;
use std::io::{self, Write};
use std::num::NonZeroU64;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError};

/// First line of a trace file; the version changes whenever the hashed events change.
pub const HEADER: &str = "axiom-smt-search-trace\t1";

const DECISION: u64 = 1;
const CONFLICT: u64 = 2;
const LEMMA: u64 = 3;
const RESTART: u64 = 4;

static RECORDING: AtomicBool = AtomicBool::new(false);
static TRACE: Mutex<Option<Trace>> = Mutex::new(None);

struct Trace {
    hash: FxHasher,
    budget: Option<NonZeroU64>,
    decisions: u64,
    conflicts: u64,
    lemmas: u64,
    restarts: u64,
    /// Conflict count of the next checkpoint row; checkpoints double so a divergence can be
    /// located within a factor of two without growing the file with the run.
    next_checkpoint: u64,
    output: File,
}

impl Trace {
    fn new(mut output: File, budget: Option<NonZeroU64>) -> io::Result<Self> {
        output.write_all(format!("{HEADER}\n").as_bytes())?;
        Ok(Self {
            hash: FxHasher::default(),
            budget,
            decisions: 0,
            conflicts: 0,
            lemmas: 0,
            restarts: 0,
            next_checkpoint: 1,
            output,
        })
    }

    fn decision(&mut self, lit: Lit) {
        self.decisions += 1;
        self.hash.write_u64(DECISION);
        self.hash.write_u32(lit.0);
    }

    /// Returns true when the conflict exhausts the budget and the end row is written.
    fn conflict(
        &mut self,
        jump: u32,
        learnt: &[Lit],
        propagations: u64,
        theory_propagations: u64,
    ) -> io::Result<bool> {
        self.conflicts += 1;
        self.hash.write_u64(CONFLICT);
        self.hash.write_u32(jump);
        self.hash.write_u64(propagations);
        self.hash.write_u64(theory_propagations);
        self.hash.write_usize(learnt.len());
        for lit in learnt {
            self.hash.write_u32(lit.0);
        }
        if self.conflicts == self.next_checkpoint {
            self.next_checkpoint = self.next_checkpoint.saturating_mul(2);
            let row = format!(
                "checkpoint\t{}\t{}\t{:016x}\n",
                self.conflicts,
                self.decisions,
                self.hash.finish()
            );
            self.output.write_all(row.as_bytes())?;
        }
        if self
            .budget
            .is_some_and(|budget| self.conflicts >= budget.get())
        {
            self.end("budget")?;
            return Ok(true);
        }
        Ok(false)
    }

    fn lemma(&mut self, lits: &[Lit], original: bool) {
        self.lemmas += 1;
        self.hash.write_u64(LEMMA);
        self.hash.write_u8(u8::from(original));
        self.hash.write_usize(lits.len());
        for lit in lits {
            self.hash.write_u32(lit.0);
        }
    }

    fn restart(&mut self) {
        self.restarts += 1;
        self.hash.write_u64(RESTART);
    }

    fn end(&mut self, reason: &str) -> io::Result<()> {
        let row = format!(
            "end\t{reason}\t{}\t{}\t{}\t{}\t{:016x}\n",
            self.decisions,
            self.conflicts,
            self.lemmas,
            self.restarts,
            self.hash.finish()
        );
        self.output.write_all(row.as_bytes())
    }
}

/// Starts a trace written to `path`, which is created or truncated. With a budget the trace
/// ends at that many conflicts; the solver keeps running unchanged either way.
pub fn start(path: &Path, budget: Option<NonZeroU64>) -> io::Result<()> {
    let trace = Trace::new(File::create(path)?, budget)?;
    *TRACE.lock().unwrap_or_else(PoisonError::into_inner) = Some(trace);
    RECORDING.store(true, Ordering::Release);
    Ok(())
}

/// Ends a trace that has not reached its budget, at process completion.
pub fn finish() {
    record(|trace| trace.end("exit").map(|()| true));
}

#[inline(always)]
pub(crate) fn recording() -> bool {
    RECORDING.load(Ordering::Relaxed)
}

/// Applies `event` to the live trace; the trace stops when `event` reports it complete or a
/// write fails, so an unwritable file never changes the search.
fn record(event: impl FnOnce(&mut Trace) -> io::Result<bool>) {
    let mut slot = TRACE.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(trace) = slot.as_mut() else {
        return;
    };
    if !matches!(event(trace), Ok(false)) {
        RECORDING.store(false, Ordering::Release);
        *slot = None;
    }
}

#[cold]
#[inline(never)]
pub(crate) fn decision(lit: Lit) {
    record(|trace| {
        trace.decision(lit);
        Ok(false)
    });
}

/// A conflict, the clause learned from it and the solver's propagation counts so far; a
/// conflict at level zero learns `[]`.
#[cold]
#[inline(never)]
pub(crate) fn conflict(jump: u32, learnt: &[Lit], propagations: u64, theory_propagations: u64) {
    record(|trace| trace.conflict(jump, learnt, propagations, theory_propagations));
}

#[cold]
#[inline(never)]
pub(crate) fn lemma(lits: &[Lit], original: bool) {
    record(|trace| {
        trace.lemma(lits, original);
        Ok(false)
    });
}

#[cold]
#[inline(never)]
pub(crate) fn restart() {
    record(|trace| {
        trace.restart();
        Ok(false)
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    fn trace(name: &str, budget: Option<u64>) -> (Trace, Scratch) {
        let path =
            std::env::temp_dir().join(format!("search-trace-{name}-{}.tsv", std::process::id()));
        let trace = Trace::new(
            File::create(&path).unwrap(),
            budget.map(|budget| NonZeroU64::new(budget).unwrap()),
        )
        .unwrap();
        (trace, Scratch(path))
    }

    fn rows(scratch: &Scratch) -> Vec<String> {
        std::fs::read_to_string(&scratch.0)
            .unwrap()
            .lines()
            .map(str::to_string)
            .collect()
    }

    fn run(trace: &mut Trace, decisions: &[u32]) -> io::Result<bool> {
        for &lit in decisions {
            trace.decision(Lit(lit));
        }
        trace.lemma(&[Lit(4), Lit(7)], false);
        trace.restart();
        trace.conflict(1, &[Lit(3), Lit(8)], 9, 2)
    }

    #[test]
    fn checkpoints_double_and_the_budget_writes_one_end_row() {
        let (mut trace, scratch) = trace("budget", Some(5));
        let ended: Vec<bool> = (0..5).map(|_| run(&mut trace, &[2]).unwrap()).collect();
        assert_eq!(ended, [false, false, false, false, true]);
        let rows = rows(&scratch);
        assert_eq!(rows[0], HEADER);
        let kinds: Vec<_> = rows[1..]
            .iter()
            .map(|row| row.split('\t').take(3).collect::<Vec<_>>().join(" "))
            .collect();
        assert_eq!(
            kinds,
            [
                "checkpoint 1 1",
                "checkpoint 2 2",
                "checkpoint 4 4",
                "end budget 5"
            ]
        );
        assert!(rows[4].starts_with("end\tbudget\t5\t5\t5\t5\t"));
    }

    #[test]
    fn the_hash_follows_event_values_and_order() {
        let hash = |decisions: &[u32]| {
            let (mut trace, _scratch) = trace("order", None);
            run(&mut trace, decisions).unwrap();
            trace.hash.finish()
        };
        assert_eq!(hash(&[2, 5]), hash(&[2, 5]));
        assert_ne!(hash(&[2, 5]), hash(&[5, 2]));
        assert_ne!(hash(&[2, 5]), hash(&[2, 4]));
        assert_ne!(hash(&[2]), hash(&[2, 2]));
        let (mut left, _left) = trace("left", None);
        let (mut right, _right) = trace("right", None);
        left.conflict(1, &[Lit(3)], 9, 2).unwrap();
        right.conflict(1, &[Lit(3)], 10, 2).unwrap();
        assert_ne!(left.hash.finish(), right.hash.finish());
    }

    #[test]
    fn an_unwritable_trace_reports_the_failure() {
        let (mut trace, scratch) = trace("unwritable", Some(1));
        assert!(Trace::new(File::open(&scratch.0).unwrap(), None).is_err());
        trace.output = File::open(&scratch.0).unwrap();
        assert!(trace.conflict(0, &[], 0, 0).is_err());
    }
}
