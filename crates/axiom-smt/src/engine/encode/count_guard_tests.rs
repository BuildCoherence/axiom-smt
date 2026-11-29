//! The count guard: on two fixed QF_UF instances the checker validates the same steps before,
//! during and after the search, runs the same ordered checks, and sees the same theory conflicts
//! and explanations as in the record. It counts calls, not the work inside a check, so it shows
//! that no step bypasses the checker and the check sequence stays the same. A change that moves a
//! count states its new counts here in the same commit.

use super::tests::{answer_status, prepared_script};
use super::*;
use crate::certify::measured_validated_steps;
use crate::engine::sat::observe::{
    take_repeated_checks_for_test, take_theory_branches_for_test, RepeatedChecks, TheoryBranches,
};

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

/// Decides `script` with Lemma checking and returns the checker's work and the repeated theory
/// clause checks, after checking the answer against the fixture's status and the validated steps
/// against the emitted ones.
fn checker_work(script: &str) -> (CheckerWork, RepeatedChecks) {
    let expected = ["sat", "unsat"]
        .into_iter()
        .find(|status| script.contains(&format!("(set-info :status {status})")))
        .expect("fixture states its status");
    let (_session, snapshot, control) = prepared_script(script);
    let mut stats = EngineStats::default();
    take_checker_marks_for_test();
    take_theory_branches_for_test();
    take_repeated_checks_for_test();
    let ((answer, _), validated_steps) =
        measured_validated_steps(|| solve_checked(&snapshot, &control, &mut stats));
    let repeats = take_repeated_checks_for_test();
    let branches = take_theory_branches_for_test();
    let marks = take_checker_marks_for_test();
    assert_eq!(answer_status(answer), expected);
    let search_start = marks.search_start.expect("fixture reaches search");
    let search_end = marks.search_end.expect("search returns");
    let (finished_steps, ordered_checks) = marks.finish.expect("answer is finished");
    // The checker starts at step 0: it validated each emitted step and nothing else.
    assert_eq!(validated_steps, finished_steps as usize);
    let work = CheckerWork {
        pre_search_steps: search_start,
        search_steps: search_end - search_start,
        post_search_steps: finished_steps - search_end,
        ordered_checks,
        theory_conflicts: stats.sat.theory_conflicts,
        explanations: stats.euf.explanations,
        branches,
    };
    (work, repeats)
}

/// The record, taken before repeat removal and the same in all four test modes.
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

/// Repeat removal's stated drop on a recorded fixture: the submissions it leaves out. Each theory
/// conflict loses the check that repeated its caller's and its second check, each explanation
/// (every `explain_var` call reaches a cached or an uncached branch) its second check, less the
/// second checks kept because selector guards were added or duplicates removed. Neither fixture
/// keeps one, as `assert_repeats` checks: 2 × 3 + 1 = 7 on sat and 2 × 151 + 11 = 313 on unsat.
const fn skipped_submissions(record: &CheckerWork) -> usize {
    2 * record.theory_conflicts as usize
        + record.branches.cached_explanations
        + record.branches.uncached_explanations
}

/// The record less the skipped submissions: each was one search-time step, validated once, and one
/// ordered check. Steps before and after the search, theory conflicts, explanations and the branch
/// counters, stepped on branch entry before the check call, stay as recorded.
fn after_repeat_removal(record: CheckerWork) -> CheckerWork {
    let skipped = skipped_submissions(&record);
    CheckerWork {
        search_steps: record.search_steps - u32::try_from(skipped).unwrap(),
        ordered_checks: record.ordered_checks - skipped,
        ..record
    }
}

/// The measured repeats match the stated drop: the `explain_var` calls are the recorded
/// explanations, no second check is kept, and the skips are two per theory conflict and one per
/// `explain_var` call less the second checks kept.
fn assert_repeats(work: &CheckerWork, repeats: RepeatedChecks, record: &CheckerWork) {
    assert_eq!(
        repeats.explained,
        record.branches.cached_explanations + record.branches.uncached_explanations
    );
    assert_eq!(
        repeats.kept, 0,
        "the fixtures add no guards and repeat no literal"
    );
    assert_eq!(
        repeats.skipped,
        2 * usize::try_from(work.theory_conflicts).unwrap() + repeats.explained - repeats.kept
    );
    assert_eq!(repeats.skipped, skipped_submissions(record));
}

#[test]
fn sat_fixture_checker_work_matches_the_record() {
    let (work, repeats) = checker_work(SAT);
    // A model is checked after the search, not by certificate steps.
    assert_eq!(work.post_search_steps, 0);
    assert_repeats(&work, repeats, &SAT_RECORD);
    assert_eq!(skipped_submissions(&SAT_RECORD), 7);
    assert_eq!(work, after_repeat_removal(SAT_RECORD));
}

#[test]
fn unsat_fixture_checker_work_matches_the_record() {
    let (work, repeats) = checker_work(UNSAT);
    assert!(work.theory_conflicts > 0, "the refutation needs search");
    // At Lemma the refutation ends with the empty trusted learned clause and its final conflict.
    assert_eq!(work.post_search_steps, 2);
    assert_repeats(&work, repeats, &UNSAT_RECORD);
    assert_eq!(skipped_submissions(&UNSAT_RECORD), 313);
    assert_eq!(work, after_repeat_removal(UNSAT_RECORD));
}

#[test]
fn count_guard_fixtures_reach_every_theory_clause_branch() {
    let counts = [SAT, UNSAT].map(|script| checker_work(script).0.branches);
    let total = |count: fn(&TheoryBranches) -> usize| counts.iter().map(count).sum::<usize>();
    assert!(total(|branches| branches.long_conflicts) > 0);
    assert!(total(|branches| branches.swapped_conflicts) > 0);
    assert!(total(|branches| branches.other_conflicts) > 0);
    assert!(total(|branches| branches.cached_explanations) > 0);
    assert!(total(|branches| branches.uncached_explanations) > 0);
}
