use super::*;
use crate::certify::UnsatEvidenceLevel;

#[test]
fn unsat_evidence_belongs_only_to_the_current_unsat_check() {
    for logic in [Logic::QfUf, Logic::QfAx] {
        let mut session = Session::try_with_config(SessionConfig {
            logic,
            ..SessionConfig::default()
        })
        .unwrap();
        assert_eq!(session.unsat_evidence_level(), None);
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        assert_eq!(session.unsat_evidence_level(), None);
        run_command(&mut session, "(declare-const p Bool)");
        run_command(&mut session, "(assert p)");
        run_command(&mut session, "(assert (not p))");
        let expected = if cfg!(feature = "certify") || logic == Logic::QfAx {
            UnsatEvidenceLevel::Lemma
        } else {
            UnsatEvidenceLevel::Trusted
        };
        for _ in 0..2 {
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
            assert_eq!(session.unsat_evidence_level(), Some(expected));
        }
        session.push(1).unwrap();
        assert_eq!(session.unsat_evidence_level(), None);
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        assert!(matches!(
            session.check(
                &[],
                CheckLimits {
                    timeout: None,
                    cancellation: Some(cancellation),
                }
            ),
            Ok(CheckStatus::Unknown(_))
        ));
        assert_eq!(session.unsat_evidence_level(), None);
    }
}

#[test]
fn quantified_unsat_records_full_evidence() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Uf,
        ..SessionConfig::default()
    })
    .unwrap();
    run_command(&mut session, "(declare-sort U 0)");
    run_command(&mut session, "(declare-const a U)");
    run_command(&mut session, "(declare-fun p (U) Bool)");
    run_command(&mut session, "(assert (forall ((x U)) (p x)))");
    run_command(&mut session, "(assert (not (p a)))");
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert_eq!(
        session.unsat_evidence_level(),
        Some(UnsatEvidenceLevel::Full)
    );
}

#[test]
#[cfg(feature = "proofs")]
fn proof_search_records_full_root_and_assumption_evidence() {
    for assumed in [false, true] {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        session.assert(p, None).unwrap();
        if !assumed {
            session.assert(not_p, None).unwrap();
        }
        let assumptions = if assumed { vec![not_p] } else { Vec::new() };
        assert_eq!(
            session.check(&assumptions, CheckLimits::default()),
            Ok(CheckStatus::Unsat)
        );
        assert_eq!(
            session.unsat_evidence_level(),
            Some(UnsatEvidenceLevel::Full)
        );
    }
}
