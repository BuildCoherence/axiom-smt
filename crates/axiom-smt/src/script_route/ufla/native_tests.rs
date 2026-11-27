use super::*;
use crate::query::CancellationToken;
use crate::reader::{FormReader, ReadOutcome};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn commands(driver: &mut Driver, source: &str) -> Result<(), String> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control())?;
    }
    Ok(())
}

fn driver(source: &str) -> Driver {
    let mut driver = Driver::new("QF_UFIDL").unwrap();
    driver.cores = true;
    commands(&mut driver, source).unwrap();
    driver
}

fn full(driver: &mut Driver) {
    let control = control();
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unsat);
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Full));
    assert!(driver.native.as_ref().unwrap().current(&control));
    assert!(!driver.has_model());
}

fn core(driver: &mut Driver) -> Result<Vec<String>, String> {
    driver
        .core_with_runtime(&CheckLimits::default(), None)
        .expect("core-enabled driver")
}

const SINGLETONS: &str = "(declare-fun f (Int) Int)\
    (assert (! (= (f 0) 0) :named zero))\
    (assert (! (= (f 0) 1) :named one))";

#[test]
fn rejected_native_purification_is_an_internal_error() {
    let mut driver = driver(SINGLETONS);
    let forms: Vec<_> = driver.levels.iter().flatten().collect();
    let script = term::read(&forms, false).unwrap();
    let control = control();
    let reason = refine::NativeRefutation::check_abstraction(
        &script,
        "(set-logic QF_LIA)(assert false)(assert false)(check-sat)",
        &control,
    )
    .err()
    .expect("the printed purification does not bind the original applications");
    full(&mut driver);
    assert_eq!(
        driver.failed_decision(DecisionFailure::refutation(reason.clone(), &control)),
        Err(reason)
    );
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
    assert_eq!(driver.reason(), None);
    assert!(core(&mut driver).is_err());
}

#[test]
fn native_refutation_failure_obeys_the_callers_stop() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    let token = CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert_eq!(
        driver.failed_decision(DecisionFailure::refutation(
            "refutation refused".into(),
            &stopped
        )),
        Ok(Decision::Unknown)
    );
    assert_eq!(driver.reason(), Some("stopped: Cancelled"));
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
    assert!(core(&mut driver).is_err());
}

#[test]
fn legacy_decision_failures_keep_their_unknown_reason() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    assert_eq!(
        driver.failed_decision(String::from("incomplete arithmetic").into()),
        Ok(Decision::Unknown)
    );
    assert_eq!(driver.reason(), Some("incomplete arithmetic"));
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn core_mode_checks_arithmetic_refutations_with_full_authority() {
    let source = "(declare-const x Int)(assert (< x 0))(assert (>= x 0))";
    let mut plain = Driver::new("QF_UFIDL").unwrap();
    commands(&mut plain, source).unwrap();
    assert_eq!(plain.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(plain.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(plain.native.is_none());

    let mut driver = driver(source);
    full(&mut driver);
    assert_eq!(core(&mut driver).unwrap(), Vec::<String>::new());
}

#[test]
fn native_two_colour_triangle_refutes_binary_disequalities() {
    let mut driver = driver(
        "(declare-fun f (Int) Int)\
         (assert (! (or (= (f 0) 0) (= (f 0) 1)) :named a))\
         (assert (! (or (= (f 1) 0) (= (f 1) 1)) :named b))\
         (assert (! (or (= (f 2) 0) (= (f 2) 1)) :named c))\
         (assert (! (distinct (f 0) (f 1)) :named ab))\
         (assert (! (distinct (f 1) (f 2)) :named bc))\
         (assert (! (distinct (f 2) (f 0)) :named ca))",
    );
    full(&mut driver);
    assert_eq!(
        core(&mut driver).unwrap(),
        vec!["a", "b", "c", "ab", "bc", "ca"]
    );
}

#[test]
fn native_core_removes_unused_named_assertions() {
    let mut driver = driver(&format!("{SINGLETONS}(assert (! true :named spare))"));
    full(&mut driver);
    assert_eq!(core(&mut driver).unwrap(), vec!["zero", "one"]);
}

#[test]
fn native_core_preserves_distinct_owners_of_identical_terms() {
    let mut driver = driver(
        "(declare-fun f (Int) Int)\
         (assert (! (= (f 0) 0) :named first))\
         (assert (! (= (f 0) 0) :named second))\
         (assert (! (= (f 0) 1) :named opposite))",
    );
    full(&mut driver);
    let core = core(&mut driver).unwrap();
    assert_eq!(core.len(), 2);
    assert!(core.iter().any(|name| name == "opposite"));
    assert!(core.iter().any(|name| name == "first" || name == "second"));
}

#[test]
fn native_core_keeps_the_top_level_owner_of_a_referenced_nested_name() {
    let mut driver = driver(
        "(declare-fun f (Int) Int)\
         (assert (! (! (= (f 0) 0) :named alias) :named |outer owner|))\
         (assert (! (not alias) :named opposite))\
         (assert (! true :named spare))",
    );
    full(&mut driver);
    assert_eq!(
        core(&mut driver).unwrap(),
        vec!["|outer owner|", "opposite"]
    );
}

#[test]
fn native_core_replays_empty_background_and_required_named_false() {
    for (source, expected) in [
        (
            "(assert false)(assert (! true :named spare))",
            Vec::<String>::new(),
        ),
        (
            "(assert true)(assert (! false :named required))",
            vec!["required".into()],
        ),
        ("(assert false)", Vec::new()),
    ] {
        let mut driver = driver(source);
        full(&mut driver);
        assert_eq!(core(&mut driver).unwrap(), expected);
    }
}

#[test]
fn native_core_refuses_ambiguous_quoted_and_simple_labels() {
    for source in [
        "(assert (! false :named same))(assert (! true :named |same|))",
        "(assert (! false :named same))(assert (! true :named same))",
    ] {
        let mut driver = driver(source);
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(driver.native.is_none());
        assert_eq!(driver.unsat_level(), None);
        assert!(core(&mut driver).is_err());
        let forms: Vec<_> = driver.levels.iter().flatten().cloned().collect();
        assert!(!crate::script_route::named_core::names(&forms).shrinkable);
    }
}

#[test]
fn native_core_rechecks_whole_list_and_empty_background_replays() {
    for (before, after, refuted) in [
        (
            SINGLETONS,
            "(declare-fun f (Int) Int)\
             (assert (! (= (f 0) 0) :named zero))\
             (assert (! (= (f 0) 0) :named one))",
            false,
        ),
        ("(assert false)", "(assert true)", false),
        (
            SINGLETONS,
            "(declare-fun p (Int) Bool)\
             (assert (! (p 0) :named zero))\
             (assert (! (not (p 0)) :named one))",
            true,
        ),
        (
            SINGLETONS,
            "(assert (! missing :named zero))(assert (! true :named one))",
            false,
        ),
        ("(assert false)", "(assert)", false),
    ] {
        let mut driver = driver(before);
        full(&mut driver);
        let replacement = self::driver(after);
        driver.levels = replacement.levels;
        if refuted {
            assert_eq!(core(&mut driver).unwrap(), vec!["zero", "one"]);
        } else {
            assert!(core(&mut driver).is_err());
        }
    }
}

#[test]
fn native_core_refuses_ambiguous_ownership_before_replay() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    let replacement = self::driver("(assert (! false :named same))(assert (! true :named |same|))");
    driver.levels = replacement.levels;
    assert_eq!(
        core(&mut driver),
        Err("ambiguous named assertion ownership".into())
    );
}

#[test]
fn native_authority_is_invalidated_by_zero_or_refused_stack_operations() {
    for (push, levels) in [
        (true, Some(0)),
        (false, Some(0)),
        (true, None),
        (false, Some(1)),
    ] {
        let mut driver = driver(SINGLETONS);
        full(&mut driver);
        let result = if push {
            driver.push(levels)
        } else {
            driver.pop(levels)
        };
        assert!(result.is_some());
        assert!(driver.native.is_none());
        assert_eq!(driver.unsat_level(), None);
        assert!(core(&mut driver).is_err());
    }
}

#[test]
fn native_authority_is_invalidated_before_refused_sort_mutation() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    assert!(commands(&mut driver, "(declare-sort Bad 1)").is_err());
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
    assert!(core(&mut driver).is_err());
    full(&mut driver);
}

#[test]
fn native_name_owners_do_not_survive_pop_and_reuse() {
    let mut driver = driver("(declare-fun f (Int) Int)");
    driver.push(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(assert (! (= (f 0) 0) :named reused))\
         (assert (! (= (f 0) 1) :named opposite))",
    )
    .unwrap();
    full(&mut driver);
    assert_eq!(core(&mut driver).unwrap(), vec!["reused", "opposite"]);
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(core(&mut driver).is_err());
    commands(&mut driver, "(assert (! (= (f 0) 1) :named reused))").unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    assert!(driver.native.is_none());
    assert!(core(&mut driver).is_err());
}

#[test]
fn native_authority_is_withdrawn_by_new_stopped_or_refused_checks() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    let token = CancellationToken::new();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    assert_eq!(driver.check(stopped).unwrap(), Decision::Unknown);
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
    assert!(core(&mut driver).is_err());
    full(&mut driver);
    commands(&mut driver, "(assert (= missing 0))").unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    assert!(driver.native.is_none());
    assert_eq!(driver.unsat_level(), None);
    assert!(core(&mut driver).is_err());
}

#[test]
fn native_core_observes_its_cancellation_and_retains_no_printable_result() {
    let mut driver = driver(SINGLETONS);
    full(&mut driver);
    let token = CancellationToken::new();
    token.cancel();
    assert!(driver
        .core_with_runtime(
            &CheckLimits {
                cancellation: Some(token),
                ..CheckLimits::default()
            },
            None
        )
        .unwrap()
        .is_err());
}

#[test]
fn native_sat_controls_preserve_unlisted_and_conditional_values() {
    for source in [
        "(declare-fun f (Int) Int)\
         (assert (or (= (f 0) 0) (= (f 0) 1)))\
         (assert (distinct (f 1) (f 0)))(assert (distinct (f 1) 0))\
         (assert (distinct (f 1) 1))",
        "(declare-fun f (Int) Int)\
         (assert (or (= (f 0) 0) (= (f 0) 1)))(assert (= (f 0) 1))",
        "(declare-fun f (Int) Int)\
         (assert (or (= (f 0) 0) (= (f 0) 1)))\
         (assert (or (= (f 1) 0) (= (f 1) 1)))\
         (assert (distinct (f 0) (f 1)))",
        "(declare-fun f (Int) Int)(assert (= (f 0) 0))\
         (assert (or (distinct (f 0) 0) (= (f 1) 1)))",
    ] {
        let mut driver = driver(source);
        let forms: Vec<_> = driver.levels.iter().flatten().collect();
        let script = term::read(&forms, false).unwrap();
        assert!(refine::refute(&script, &control()).unwrap().is_none());
        assert_ne!(
            driver.check(control()).unwrap(),
            Decision::Unsat,
            "{source}"
        );
        assert!(driver.native.is_none());
        assert_eq!(driver.unsat_level(), None);
        assert!(core(&mut driver).is_err());
    }
}

fn route() -> Option<crate::script_route::ScriptRoute> {
    Some(crate::script_route::ScriptRoute {
        logic: "QF_UFIDL".into(),
        driver: Box::new(driver(SINGLETONS)),
        last: None,
        state: crate::script_route::RouteState {
            cores: true,
            ..crate::script_route::RouteState::default()
        },
    })
}

fn serve(
    route: &mut Option<crate::script_route::ScriptRoute>,
    source: &str,
    limits: &CheckLimits,
) -> Vec<Option<crate::script_route::Reply>> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut replies = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        replies.push(crate::script_route::serve_with_core_limits(
            route,
            form,
            false,
            crate::query::ProofMode::Disabled,
            limits,
            None,
            Some(&CheckLimits::default()),
        ));
    }
    replies
}

#[test]
fn refused_protocol_checks_and_mutations_withdraw_native_core_authority() {
    use crate::script_route::Reply;
    for mutation in [
        "(check-sat-assuming ())",
        "(check-sat-assuming (true))",
        "(reset-assertions extra)",
        "(reset extra)",
        "(set-logic QF_UFIDL)",
    ] {
        let mut route = route();
        let initial = serve(
            &mut route,
            "(check-sat)(get-unsat-core)",
            &CheckLimits::default(),
        );
        assert!(matches!(&initial[1], Some(Reply::Core(names)) if names == &["zero", "one"]));
        let refused = serve(&mut route, mutation, &CheckLimits::default());
        assert!(
            matches!(&refused[0], Some(Reply::Refused(_))),
            "{mutation}: {refused:?}"
        );
        let after = serve(&mut route, "(get-unsat-core)", &CheckLimits::default());
        assert!(
            matches!(&after[0], Some(Reply::Refused(_))),
            "{mutation}: {after:?}"
        );
    }
}

#[test]
fn stopped_protocol_check_withdraws_native_core_authority() {
    use crate::script_route::Reply;
    let mut route = route();
    let initial = serve(
        &mut route,
        "(check-sat)(get-unsat-core)",
        &CheckLimits::default(),
    );
    assert!(matches!(&initial[1], Some(Reply::Core(_))));
    let token = CancellationToken::new();
    token.cancel();
    let stopped = serve(
        &mut route,
        "(check-sat)",
        &CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        },
    );
    assert!(!matches!(
        &stopped[0],
        Some(Reply::Status(crate::session::CheckStatus::Unsat))
    ));
    let after = serve(&mut route, "(get-unsat-core)", &CheckLimits::default());
    assert!(matches!(&after[0], Some(Reply::Refused(_))));
}

#[cfg(feature = "certify")]
#[test]
fn reset_assertions_discards_native_names_and_rechecks_the_empty_background() {
    use crate::script_route::Reply;
    let mut route = route();
    let initial = serve(
        &mut route,
        "(check-sat)(get-unsat-core)",
        &CheckLimits::default(),
    );
    assert!(matches!(&initial[1], Some(Reply::Core(_))));
    let after = serve(
        &mut route,
        "(reset-assertions)(get-unsat-core)(check-sat)",
        &CheckLimits::default(),
    );
    assert_eq!(after[0], Some(Reply::Success));
    assert!(matches!(&after[1], Some(Reply::Refused(_))));
    assert!(!matches!(
        &after[2],
        Some(Reply::Status(crate::session::CheckStatus::Unsat))
    ));
}

#[test]
fn equal_class_domain_intersection_never_omits_its_equality_reason() {
    let domains = "(declare-fun f (Int) Int)\
        (assert (or (= (f 0) 0) (= (f 0) 1)))\
        (assert (or (= (f 1) 2) (= (f 1) 3)))";
    for equal in [false, true] {
        let source = if equal {
            format!("{domains}(assert (= (f 0) (f 1)))")
        } else {
            domains.into()
        };
        let mut driver = driver(&source);
        let forms: Vec<_> = driver.levels.iter().flatten().collect();
        let script = term::read(&forms, false).unwrap();
        assert!(refine::refute(&script, &control()).unwrap().is_none());
        let decision = driver.check(control()).unwrap();
        if equal {
            assert_eq!(decision, Decision::Unsat);
            assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Full));
            assert!(driver.native.as_ref().unwrap().current(&control()));
            assert_eq!(core(&mut driver).unwrap(), Vec::<String>::new());
        } else {
            assert_eq!(decision, Decision::Sat);
            assert!(driver.native.is_none());
            assert_ne!(driver.unsat_level(), Some(UnsatEvidenceLevel::Full));
            assert!(core(&mut driver).is_err());
        }
    }
}

#[test]
fn core_abstraction_refutes_boolean_contradictions_without_function_congruence() {
    for (source, refuted) in [
        (
            "(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const w Int)\
         (declare-fun f (Int Int) Int)(assert (= x y))(assert (= z w))\
         (assert (distinct (f x z) (f y w)))",
            false,
        ),
        (
            "(declare-fun p (Int) Bool)(assert (p 0))(assert (not (p 0)))",
            true,
        ),
        (
            "(declare-fun p (Int) Bool)(assert (not (p 0)))(assert (p 0))",
            true,
        ),
    ] {
        let mut driver = driver(source);
        let forms: Vec<_> = driver.levels.iter().flatten().collect();
        let script = term::read(&forms, false).unwrap();
        assert!(refine::refute(&script, &control()).unwrap().is_none());
        if refuted {
            full(&mut driver);
            assert_eq!(core(&mut driver).unwrap(), Vec::<String>::new());
        } else {
            driver.check(control()).unwrap();
            assert!(driver.native.is_none());
            assert_ne!(driver.unsat_level(), Some(UnsatEvidenceLevel::Full));
            assert!(core(&mut driver).is_err());
        }
    }
}

fn replay_selection(
    forms: &[SExpr],
    names: &crate::script_route::named_core::Names,
    kept: &[bool],
    control: Rc<CheckControl>,
    after_check: impl FnOnce(&Driver, &CheckControl),
) -> crate::script_route::named_core::Probe {
    use crate::script_route::named_core::Probe;
    let mut selected = Driver::new("QF_UFIDL").unwrap();
    selected.levels = vec![
        crate::script_route::named_core::selected(forms, names, kept)
            .into_iter()
            .cloned()
            .collect(),
    ];
    let decision = selected.check(control.clone());
    after_check(&selected, &control);
    match decision {
        Ok(Decision::Unsat)
            if selected
                .native
                .as_ref()
                .is_some_and(|receipt| receipt.current(&control)) =>
        {
            Probe::CheckedUnsat
        }
        Ok(Decision::Sat) => Probe::Sat,
        _ => Probe::Inconclusive,
    }
}

#[test]
fn a_fresh_full_subset_veto_releases_nothing_before_a_fresh_whole_list_replay() {
    use crate::script_route::named_core::{self, Probe, ProbePhase};
    use std::cell::Cell;
    let mut driver = driver(&format!("{SINGLETONS}(assert (! true :named spare))"));
    full(&mut driver);
    let forms: Vec<_> = driver.levels.iter().flatten().cloned().collect();
    let names = named_core::names(&forms);
    let final_replayed = Cell::new(false);
    let released = named_core::release(
        &names,
        vec![true; names.entries.len()],
        &CheckLimits::default(),
        None,
        |kept, control, phase| {
            let result = replay_selection(&forms, &names, kept, control, |_, _| {});
            if phase == ProbePhase::Final {
                assert_eq!(result, Probe::CheckedUnsat);
                final_replayed.set(true);
                Probe::Inconclusive
            } else {
                result
            }
        },
    );
    assert!(final_replayed.get());
    assert_eq!(released, None);
    assert_eq!(
        replay_selection(
            &forms,
            &names,
            &vec![true; names.entries.len()],
            control(),
            |_, _| {},
        ),
        Probe::CheckedUnsat
    );
}

#[test]
fn cancellation_after_a_successful_full_subset_replay_prevents_core_release() {
    use crate::script_route::named_core::{self, ProbePhase};
    use std::cell::Cell;
    let mut driver = driver(&format!("{SINGLETONS}(assert (! true :named spare))"));
    full(&mut driver);
    let forms: Vec<_> = driver.levels.iter().flatten().cloned().collect();
    let names = named_core::names(&forms);
    let token = CancellationToken::new();
    let limits = CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    };
    let final_replayed = Cell::new(false);
    let released = named_core::release(
        &names,
        vec![true; names.entries.len()],
        &limits,
        None,
        |kept, control, phase| {
            replay_selection(&forms, &names, kept, control, |selected, control| {
                if phase == ProbePhase::Final {
                    assert_eq!(selected.unsat_level(), Some(UnsatEvidenceLevel::Full));
                    let receipt = selected.native.as_ref().unwrap();
                    assert!(receipt.current(control));
                    final_replayed.set(true);
                    token.cancel();
                    assert!(!receipt.current(control));
                }
            })
        },
    );
    assert!(final_replayed.get());
    assert_eq!(released, None);
    assert!(driver.core_with_runtime(&limits, None).unwrap().is_err());
}

#[test]
fn native_unsat_reports_the_sessions_evidence() {
    let source = "(declare-const p Bool)(assert p)(assert (not p))";
    let driver = driver(source);
    let commands: Vec<_> = driver.levels.iter().flatten().collect();
    let expected = if cfg!(feature = "certify") {
        UnsatEvidenceLevel::Lemma
    } else {
        UnsatEvidenceLevel::Trusted
    };
    assert_eq!(
        mixed::native(&commands, crate::query::Logic::QfUf, &control()).unwrap(),
        Err(expected)
    );
    for logic in [
        crate::query::Logic::QfBv,
        crate::query::Logic::QfUfBv,
        crate::query::Logic::QfAufbv,
    ] {
        assert_eq!(
            mixed::native(&commands, logic, &control()).unwrap(),
            Err(UnsatEvidenceLevel::Lemma)
        );
    }
}

#[test]
#[cfg(not(feature = "certify"))]
fn mixed_consumer_withholds_a_trusted_native_refutation() {
    let mut driver = Driver::new("QF_UFBVLIA").unwrap();
    driver.mixed = Some(crate::query::Logic::QfUf);
    commands(
        &mut driver,
        "(declare-const p Bool)(assert p)(assert (not p))",
    )
    .unwrap();
    assert_eq!(
        driver.check_at(control(), UnsatEvidenceLevel::Lemma),
        Ok(Decision::Unknown)
    );
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
    assert_eq!(
        driver.check_at(control(), UnsatEvidenceLevel::Trusted),
        Ok(Decision::Unsat)
    );
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Trusted));
}
