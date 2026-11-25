//! The symmetry producer skips a restriction whose clause is already asserted and still counts
//! its member as used, so the next clause it emits names that member too: such checks keep
//! their answers.

use super::orbit_normal_verify_tests::{
    checked_symmetry_statuses, respelled_symmetric_checks, SYMMETRIC_SCRIPTS,
};
use super::*;

fn ranges(candidates: &[&str], members: &[&str]) -> String {
    candidates
        .iter()
        .map(|candidate| {
            let leaves = members
                .iter()
                .map(|member| format!("(= {candidate} {member})"))
                .collect::<Vec<_>>();
            format!("(assert (or {}))", leaves.join(" "))
        })
        .collect()
}

/// `candidate` is one of every two members.
fn pairs(candidate: &str, members: &[&str]) -> String {
    let mut script = String::new();
    for (index, first) in members.iter().enumerate() {
        for second in &members[index + 1..] {
            script.push_str(&format!(
                "(assert (or (= {candidate} {first}) (= {candidate} {second})))"
            ));
        }
    }
    script
}

#[test]
fn a_check_keeps_its_answer_when_a_restriction_clause_is_already_asserted() {
    const PRELUDE: &str = "(declare-sort U 0)(declare-const c0 U)(declare-const c1 U)\
        (declare-const c2 U)(declare-const c3 U)(declare-const x U)(declare-const y U)\
        (declare-const z U)(declare-fun g (U) U)";
    const THREE: [&str; 3] = ["c0", "c1", "c2"];
    const FOUR: [&str; 4] = ["c0", "c1", "c2", "c3"];
    let units = |members: &[&str]| {
        members
            .iter()
            .map(|member| format!("(assert (= x {member}))"))
            .collect::<String>()
    };
    for (body, expected) in [
        (
            units(&THREE)
                + "(assert (or (= (g x) c2) (= c0 (g x)) (= (g x) c1)))\
                   (assert (or (= c0 x) (= x c1) (= c2 x)))",
            CheckStatus::Sat,
        ),
        (
            ranges(&["x", "y"], &THREE) + &units(&THREE) + "(assert (not (= y x)))",
            CheckStatus::Unsat,
        ),
        (
            ranges(&["x", "y", "z"], &FOUR) + &pairs("y", &FOUR) + "(assert (not (= x y)))",
            CheckStatus::Sat,
        ),
        (
            ranges(&["x", "y", "z"], &FOUR)
                + &pairs("y", &FOUR)
                + &pairs("x", &FOUR)
                + "(assert (not (= x y)))(assert (not (= z x)))(assert (not (= z y)))",
            CheckStatus::Unsat,
        ),
        (
            ranges(&["x", "y", "(g y)"], &FOUR) + &units(&FOUR) + "(assert (not (= (g y) y)))",
            CheckStatus::Unsat,
        ),
        (
            ranges(&["x", "y"], &THREE)
                + "(assert (and (= x c0) (= x c1) (= x c2)))(assert (= (g y) x))",
            CheckStatus::Sat,
        ),
    ] {
        assert_eq!(
            checked_symmetry_statuses(&format!("{PRELUDE}{body}(check-sat)")),
            [(expected, true)],
            "{body}"
        );
    }
}

/// The images mention `x`, which has a range, so some restriction clauses are already asserted.
#[test]
fn checked_symmetry_accepts_the_producer_restrictions_beside_asserted_candidate_equalities() {
    let (symmetric, sat, unsat) = respelled_symmetric_checks(0x0844_c0de, "x");
    assert!(
        symmetric > SYMMETRIC_SCRIPTS / 2 && sat > 20 && unsat > 20,
        "{symmetric} {sat} {unsat}"
    );
}
