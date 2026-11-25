#[test]
fn satisfiable_memberships_refuse_empty_invariants() {
    use super::super::stab_cert_format::Term;
    use crate::regular_language::CodePoint;
    for (literal, members, reason) in [
        ("", vec![], Failure::Initial),
        (
            "a",
            vec![Tuple {
                positive: vec![3],
                negative: vec![],
            }],
            Failure::Successor,
        ),
        (
            "",
            vec![Tuple {
                positive: vec![1],
                negative: vec![],
            }],
            Failure::Accepting,
        ),
    ] {
        let system = input(&format!("(assert (str.in_re x (str.to_re \"{literal}\")))"));
        let word = literal
            .chars()
            .map(|c| CodePoint::new(u32::from(c)).unwrap())
            .collect();
        assert!(super::super::stab_solve::recheck_witness(
            &system,
            &[(0, word)],
            budget(),
            &control()
        )
        .unwrap());
        let cert = Certificate {
            terms: vec![Term::Empty, Term::Epsilon, Term::All, Term::Class(97, 97)],
            words: vec![],
            components: vec![(vec![if literal.is_empty() { 1 } else { 3 }], true)],
            members,
        };
        refused(&system, cert, reason);
    }
}

#[test]
fn a_foreign_certificate_cannot_refute_a_satisfiable_original() {
    use crate::regular_language::CodePoint;
    let empty =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let original = input(
        "(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x (str.to_re \"b\"))))",
    );
    assert!(super::super::stab_solve::recheck_witness(
        &original,
        &[(0, vec![CodePoint::new(97).unwrap()])],
        budget(),
        &control()
    )
    .unwrap());
    refused(&original, certificate(&empty), Failure::Source);
}

#[test]
fn factored_source_memberships_have_checked_closures() {
    for assertions in [
        "(assert (str.in_re x (re.inter re.allchar (str.to_re \"a\")))) (assert (not (str.in_re x (str.to_re \"a\"))))",
        r#"(assert (str.in_re x (re.diff (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "b")))) (assert (not (str.in_re x (str.to_re "a"))))"#,
        r#"(assert (str.in_re x (str.to_re "a"))) (assert (not (str.in_re x (re.union (str.to_re "a") (str.to_re "b")))))"#,
    ] {
        let system = input(assertions);
        verify(&system, 0, certificate(&system), budget(), &control()).unwrap();
    }
}

#[test]
fn shared_nullable_residuals_stay_within_the_checker_bound() {
    use super::super::stab_cert_terms::Expr;
    let live = control();
    let mut theory = Theory::new(NfaBudget::new(10_000, 10_000, 10_000), &live).unwrap();
    let mut root = theory.make(Expr::Char(98, 98)).unwrap();
    for upper in 2..=21 {
        let repeated = theory.make(Expr::Count(root, 0, upper)).unwrap();
        root = theory.make(Expr::Or(vec![root, repeated])).unwrap();
    }
    assert_eq!(theory.partition(&[root]).unwrap(), vec![0, 98, 99, 196608]);
    assert!(theory.step(root, 97).unwrap().is_empty());
}

#[test]
fn producer_emits_members_only_after_an_empty_search() {
    let satisfiable = input(r#"(assert (str.in_re x (str.to_re "a")))"#);
    let (word, _, cert) =
        super::super::stab_lazy::memberships(&satisfiable, 0, budget(), &control(), false).unwrap();
    assert!(word.is_some());
    assert!(cert.is_none());
    let empty =
        input(r#"(assert (str.in_re x (str.to_re "a"))) (assert (not (str.in_re x re.all)))"#);
    let (word, _, cert) =
        super::super::stab_lazy::memberships(&empty, 0, budget(), &control(), false).unwrap();
    assert!(word.is_none());
    let cert = cert.unwrap();
    assert!(!cert.members.is_empty());
    verify(&empty, 0, cert, budget(), &control()).unwrap();
}

#[test]
fn copying_the_certificate_is_charged_to_the_producer() {
    let live = control();
    let mut meter =
        super::super::stab_lazy::Meter::new(NfaBudget::new(100, 100, 2), &live).unwrap();
    assert!(matches!(
        super::super::stab_rx::Arena::new().evidence(Vec::new(), Vec::new(), &mut meter),
        Err(NfaError::Incomplete {
            bound: crate::engine::nfa::NfaBound::Work,
            ..
        })
    ));
}
