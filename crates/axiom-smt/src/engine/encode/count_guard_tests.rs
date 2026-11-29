//! The count guard: on two fixed QF_UF instances the checker validates the same steps before,
//! during and after the search, runs the same ordered checks, and sees the same theory conflicts
//! and explanations as in the record. It counts calls, not the work inside a check, so it shows
//! that no step bypasses the checker and the check sequence stays the same. A change that moves a
//! count states its new counts here in the same commit.

use super::tests::{answer_status, prepared_script};
use super::*;
use crate::certify::measured_validated_steps;
use crate::engine::sat::observe::{take_theory_branches_for_test, TheoryBranches};

const SAT: &str = include_str!("../../../tests/fixtures/qf-uf-count-guard/sat.smt2");
const UNSAT: &str = include_str!("../../../tests/fixtures/qf-uf-count-guard/unsat.smt2");

/// The checker's work on one fixture, its steps split by the marks around the search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CheckerWork {
    pre_search_steps: u32,
    search_steps: u32,
    post_search_steps: u32,
    ordered_checks: usize,
    theory_conflicts: u64,
    explanations: u64,
    branches: TheoryBranches,
}

/// Decides `script` with Lemma checking and returns the checker's work, after checking the answer
/// against the fixture's status and the validated steps against the emitted ones.
fn checker_work(script: &str) -> CheckerWork {
    let expected = ["sat", "unsat"]
        .into_iter()
        .find(|status| script.contains(&format!("(set-info :status {status})")))
        .expect("fixture states its status");
    let (_session, snapshot, control) = prepared_script(script);
    let mut stats = EngineStats::default();
    take_checker_marks_for_test();
    take_theory_branches_for_test();
    let ((answer, _), validated_steps) =
        measured_validated_steps(|| solve_checked(&snapshot, &control, &mut stats));
    let branches = take_theory_branches_for_test();
    let marks = take_checker_marks_for_test();
    assert_eq!(answer_status(answer), expected);
    let search_start = marks.search_start.expect("fixture reaches search");
    let search_end = marks.search_end.expect("search returns");
    let (finished_steps, ordered_checks) = marks.finish.expect("answer is finished");
    // The checker starts at step 0: it validated each emitted step and nothing else.
    assert_eq!(validated_steps, finished_steps as usize);
    CheckerWork {
        pre_search_steps: search_start,
        search_steps: search_end - search_start,
        post_search_steps: finished_steps - search_end,
        ordered_checks,
        theory_conflicts: stats.sat.theory_conflicts,
        explanations: stats.euf.explanations,
        branches,
    }
}

/// The record, the same in all four test modes.
const SAT_RECORD: CheckerWork = CheckerWork {
    pre_search_steps: 310,
    search_steps: 14,
    post_search_steps: 0,
    ordered_checks: 11,
    theory_conflicts: 3,
    explanations: 1,
    branches: TheoryBranches {
        long_conflicts: 0,
        swapped_conflicts: 2,
        other_conflicts: 1,
        cached_explanations: 1,
        uncached_explanations: 0,
    },
};

const UNSAT_RECORD: CheckerWork = CheckerWork {
    pre_search_steps: 287,
    search_steps: 652,
    post_search_steps: 2,
    ordered_checks: 478,
    theory_conflicts: 151,
    explanations: 13,
    branches: TheoryBranches {
        long_conflicts: 146,
        swapped_conflicts: 4,
        other_conflicts: 1,
        cached_explanations: 8,
        uncached_explanations: 3,
    },
};

#[test]
fn sat_fixture_checker_work_matches_the_record() {
    let work = checker_work(SAT);
    // A model is checked after the search, not by certificate steps.
    assert_eq!(work.post_search_steps, 0);
    assert_eq!(work, SAT_RECORD);
}

#[test]
fn unsat_fixture_checker_work_matches_the_record() {
    let work = checker_work(UNSAT);
    assert!(work.theory_conflicts > 0, "the refutation needs search");
    // At Lemma the refutation ends with the empty trusted learned clause and its final conflict.
    assert_eq!(work.post_search_steps, 2);
    assert_eq!(work, UNSAT_RECORD);
}

#[test]
fn count_guard_fixtures_reach_every_theory_clause_branch() {
    let counts = [SAT, UNSAT].map(|script| checker_work(script).branches);
    let total = |count: fn(&TheoryBranches) -> usize| counts.iter().map(count).sum::<usize>();
    assert!(total(|branches| branches.long_conflicts) > 0);
    assert!(total(|branches| branches.swapped_conflicts) > 0);
    assert!(total(|branches| branches.other_conflicts) > 0);
    assert!(total(|branches| branches.cached_explanations) > 0);
    assert!(total(|branches| branches.uncached_explanations) > 0);
}
