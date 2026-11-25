use crate::engine::sat::SolveResult;

use super::super::super::pipeline::Stats;
use super::*;

fn unsat_run(level: UnsatEvidenceLevel) -> Run {
    Run {
        answer: Answer::CheckedUnsat { level },
        support: None,
        raw: SolveResult::Unsat,
        sat_originals: false,
        unsat_level: Some(level),
        stats: Stats::default(),
        legacy_accepted: 0,
        legacy_refused: 0,
        costs: [0; 4],
        reason: None,
        stopped_in: None,
    }
}

#[test]
fn lemma_evidence_is_a_checked_unsat() {
    assert!(matches!(
        decision_from_run(unsat_run(UnsatEvidenceLevel::Lemma)),
        Decision::CheckedUnsat
    ));
}

#[test]
fn any_other_evidence_level_is_incomplete_and_named() {
    for (level, name) in [
        (UnsatEvidenceLevel::Trusted, "Trusted"),
        (UnsatEvidenceLevel::Full, "Full"),
    ] {
        match decision_from_run(unsat_run(level)) {
            Decision::Incomplete(detail) => {
                assert_eq!(detail, format!("unchecked level {name}"));
            }
            other => panic!("{name}: {other:?}"),
        }
    }
}
