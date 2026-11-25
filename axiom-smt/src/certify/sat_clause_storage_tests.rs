use super::*;
use crate::query::CheckLimits;
use crate::session::Session;

#[test]
fn clause_bindings_preserve_the_last_index_and_reject_the_next() {
    let snapshot = snapshot();
    for retain in [false, true] {
        let mut checker = checker(&snapshot, retain);
        checker.sat_bindings.push(checker.sat_bindings[0]);
        let last = vec![vec![literal(1)].into_boxed_slice()];
        assert!(checker.sat_clauses_current(&last, &[]).is_ok());
        let next = vec![vec![literal(2)].into_boxed_slice()];
        assert_eq!(
            checker.sat_clauses_current(&next, &[]),
            Err(CertificateError::InvalidDefinition)
        );
    }
}

fn snapshot() -> QuerySnapshot {
    let mut session = Session::new();
    let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
    session.assert(truth, None).unwrap();
    session.prepare_query(&[], CheckLimits::default()).unwrap()
}

fn checker(snapshot: &QuerySnapshot, retain: bool) -> CertificateChecker<'_> {
    let binding = CheckBinding::for_snapshot(snapshot).unwrap();
    let mut checker =
        CertificateChecker::new(snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
    if !retain {
        checker.lrat = None;
    }
    checker.sat_bindings.push((
        TermRef::Original(snapshot.term_table().node(0).term),
        ScopeId::FULL,
    ));
    checker
}

fn literal(variable: u32) -> SatLiteral {
    SatLiteral {
        variable,
        positive: true,
    }
}

#[test]
fn clause_storage_preserves_full_checking_and_the_sole_empty_clause() {
    let snapshot = snapshot();
    let retained = checker(&snapshot, true);
    let discarded = checker(&snapshot, false);
    let shapes: &[&[&[SatLiteral]]] = &[
        &[],
        &[&[]],
        &[&[literal(0)]],
        &[&[], &[]],
        &[&[literal(0)], &[]],
    ];
    for shape in shapes {
        let clauses = shape
            .iter()
            .map(|clause| clause.to_vec().into_boxed_slice())
            .collect::<Vec<_>>();
        let expected = retained.sat_clauses(&clauses, &[]).unwrap();
        let actual = discarded.sat_clauses(&clauses, &[]).unwrap();
        if clauses.len() == 1 && clauses[0].is_empty() {
            assert_eq!(actual, expected);
        } else {
            assert!(actual.is_empty());
        }
        assert_eq!(expected.len(), clauses.len());
    }
}

#[test]
fn discarded_clauses_validate_every_binding_and_allow_pending_variables() {
    let snapshot = snapshot();
    let retained = checker(&snapshot, true);
    let discarded = checker(&snapshot, false);
    let bound = TermRef::Original(snapshot.term_table().node(0).term);
    for pending in [&[][..], &[(99, bound, ScopeId::FULL)][..]] {
        for clauses in [
            vec![vec![literal(0), literal(99)].into_boxed_slice()],
            vec![
                vec![literal(0)].into_boxed_slice(),
                vec![literal(99)].into_boxed_slice(),
            ],
        ] {
            let expected = if pending.is_empty() {
                Err(CertificateError::InvalidDefinition)
            } else {
                Ok(())
            };
            assert_eq!(
                discarded.sat_clauses(&clauses, pending).map(|_| ()),
                expected
            );
            assert_eq!(
                retained.sat_clauses(&clauses, pending).map(|_| ()),
                expected
            );
        }
    }
}

#[test]
fn packed_sat_clauses_match_the_packing_of_their_built_clauses() {
    let snapshot = snapshot();
    let mut checker = checker(&snapshot, true);
    for _ in 0..7 {
        checker.sat_bindings.push(checker.sat_bindings[0]);
    }
    let negative = |variable| SatLiteral {
        variable,
        positive: false,
    };
    let shapes: &[&[&[SatLiteral]]] = &[
        &[&[]],
        &[&[literal(3)]],
        &[&[negative(7), literal(0), literal(7)]],
        &[&[
            literal(1),
            negative(2),
            literal(3),
            negative(4),
            literal(5),
            negative(6),
        ]],
        &[&[negative(5)], &[], &[literal(2), literal(6)]],
    ];
    for shape in shapes {
        let clauses = shape
            .iter()
            .map(|clause| clause.to_vec().into_boxed_slice())
            .collect::<Vec<_>>();
        let built = checker.sat_clauses(&clauses, &[]).unwrap();
        let packed = checker.prepare_sat_clauses(&clauses).unwrap();
        let lrat = checker.lrat.as_mut().unwrap();
        let expected = lrat.prepare_clauses(&built).unwrap();
        assert_eq!(
            lrat.literals_for_test(&packed),
            lrat.literals_for_test(&expected)
        );
    }
    let unbound = vec![vec![literal(1), literal(8)].into_boxed_slice()];
    assert!(matches!(
        checker.prepare_sat_clauses(&unbound),
        Err(CertificateError::InvalidDefinition)
    ));
}
