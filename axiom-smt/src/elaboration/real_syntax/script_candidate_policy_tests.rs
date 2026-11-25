use crate::engine::theory::lra::join::policy_test;

#[test]
fn pure_real_candidates_opt_in_without_changing_the_final_checker() {
    let script = script("LRA", TRUE_BODY);
    let (receipt, policies, attempts) = policy_test::record(None, 16_000_000, || {
        script.check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK)
    });
    assert!(receipt.is_some());
    assert!(attempts > 1);
    let (checker, producer) = policies.split_last().unwrap();
    assert!(!checker.bounded && !checker.propagation && checker.model_phases);
    assert!(!producer.is_empty());
    for policy in producer {
        assert_eq!(policy.bounded, cfg!(feature = "certify"));
        assert_eq!(policy.propagation, cfg!(feature = "certify"));
        assert!(policy.model_phases);
    }
}

#[test]
fn checked_propagation_finds_a_closed_candidate_inside_the_work_cap() {
    let source =
        include_str!("../../../tests/fixtures/quantified_candidate/closed_real_candidate.smt2");
    let script = script("LRA", source);
    let receipt =
        script.check_closed_quantified(&script.live(), &control(), CLOSED_QUANTIFIED_WORK);
    assert_eq!(receipt.is_some(), cfg!(feature = "certify"));
    if let Some(receipt) = receipt {
        assert_eq!(receipt.answer, ScriptAnswer::Sat);
    }
}

#[test]
fn parent_stops_during_candidate_search_prevent_retry_and_fallback() {
    for deadline in [false, true] {
        with_state(State::default(), || {
            let token = CancellationToken::new();
            let expired = Rc::new(std::cell::Cell::new(false));
            let clock = Rc::clone(&expired);
            let parent = Rc::new(CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: deadline.then_some(std::time::Duration::from_secs(1)),
                    cancellation: Some(token.clone()),
                },
                move || std::time::Duration::from_secs(if clock.get() { 2 } else { 0 }),
            ));
            let before: Box<dyn Fn()> = Box::new(move || {
                if deadline {
                    expired.set(true);
                } else {
                    token.cancel();
                }
            });
            let script = script("LRA", TRUE_BODY);
            let (result, policies, attempts) =
                policy_test::record(Some(before), 16_000_000, || {
                    script.check_for_core(Rc::clone(&parent))
                });
            assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
            assert!(parent.poll().is_err());
            assert_eq!(policies.len(), 1);
            assert_eq!(attempts, 1);
            assert_eq!(policies[0].bounded, cfg!(feature = "certify"));
            assert_eq!(STATE.with(|s| s.borrow().fallbacks), 0);
        });
    }
}

#[test]
fn exhausting_optional_propagation_work_keeps_the_ground_solve_available() {
    for (body, expected) in [
        ("(declare-const x Real)(assert (> x 0))", ScriptAnswer::Sat),
        (
            "(declare-const x Real)(assert (> x 0))(assert (< x 0))",
            ScriptAnswer::Unsat,
        ),
    ] {
        let script = script("QF_LRA", body);
        let ((answer, _), policies, _) = policy_test::record(None, 0, || {
            script.check_quantified_candidate(true, control())
        });
        assert_eq!(answer, expected);
        assert_eq!(policies.len(), 1);
        assert_eq!(policies[0].propagation, cfg!(feature = "certify"));
    }
}
