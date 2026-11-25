#[test]
fn certificate_allowance_tracks_charged_work_and_debits_emission() {
    use super::super::stab_lazy::{certificate_allowance, Usage};
    assert_eq!(certificate_allowance(123).unwrap(), 861);
    assert_eq!(certificate_allowance(0).unwrap(), 0);
    assert!(matches!(
        certificate_allowance(u64::MAX),
        Err(NfaError::Incomplete {
            bound: crate::engine::nfa::NfaBound::Work,
            ..
        })
    ));
    assert_eq!(
        Usage {
            producer: 123,
            emission: 17
        }
        .remaining()
        .unwrap(),
        844
    );
    assert!(Usage {
        producer: 1,
        emission: 8
    }
    .remaining()
    .is_err());
}

#[test]
fn producer_counts_only_successful_charges() {
    let live = control();
    let mut meter = super::super::stab_lazy::Meter::new(NfaBudget::new(1, 0, 3), &live).unwrap();
    assert_eq!(meter.work, 1);
    meter.charge().unwrap();
    assert_eq!(meter.work, 2);
    meter.charge().unwrap();
    assert_eq!(meter.work, 3);
    assert!(meter.charge().is_err());
    assert_eq!(meter.work, 3);
}

#[test]
fn checker_accepts_exact_allowance_and_refuses_one_unit_short() {
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    let cert = certificate(&system);
    let work = verify(&system, 0, cert.clone(), budget(), &control())
        .unwrap()
        .work;
    let exact =
        verify_with_allowance(&system, 0, cert.clone(), budget(), &control(), Some(work)).unwrap();
    assert_eq!(exact.work, work);
    let floor = NfaBudget::new(200_000, 800_000, work - 1);
    verify_with_allowance(&system, 0, cert.clone(), floor, &control(), Some(work)).unwrap();
    for allowance in [work - 1, 0] {
        assert!(matches!(
            verify_with_allowance(&system, 0, cert.clone(), floor, &control(), Some(allowance)),
            Err(Error::Construction(NfaError::Incomplete {
                bound: crate::engine::nfa::NfaBound::Work,
                ..
            }))
        ));
    }
}

#[test]
fn checker_allowance_counts_state_and_edge_allocations() {
    use super::super::stab_cert_terms::Expr;
    let live = control();
    for allowance in [6, 7] {
        let mut theory =
            Theory::with_allowance(NfaBudget::new(200_000, 800_000, 6), &live, Some(allowance))
                .unwrap();
        theory.make(Expr::Char(97, 97)).unwrap();
        theory.member().unwrap();
        let result = theory.edge();
        assert_eq!(result.is_ok(), allowance == 7);
        if result.is_ok() {
            assert_eq!(theory.work, 7);
        }
    }
}

#[test]
fn checker_allowance_preserves_state_and_edge_caps() {
    use super::super::stab_cert_terms::Expr;
    use crate::engine::nfa::NfaBound;
    let live = control();
    let mut states =
        Theory::with_allowance(NfaBudget::new(1, 20, 10_000), &live, Some(100_000)).unwrap();
    assert!(matches!(
        states.make(Expr::Char(97, 97)),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::States,
            ..
        }))
    ));
    let mut members =
        Theory::with_allowance(NfaBudget::new(1, 20, 10_000), &live, Some(100_000)).unwrap();
    assert!(matches!(
        members.member(),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::States,
            ..
        }))
    ));
    let mut edges =
        Theory::with_allowance(NfaBudget::new(20, 0, 10_000), &live, Some(100_000)).unwrap();
    assert!(matches!(
        edges.edge(),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::Edges,
            ..
        }))
    ));
    let mut allocations =
        Theory::with_allowance(NfaBudget::new(20, 20, 2), &live, Some(100_000)).unwrap();
    allocations.make(Expr::Char(97, 97)).unwrap();
    assert!(matches!(
        allocations.make(Expr::Char(98, 98)),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        }))
    ));
}

#[test]
fn checker_polls_during_funded_allocation() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let calls = Rc::new(Cell::new(0));
    let seen = calls.clone();
    let stop_at = Rc::new(Cell::new(u32::MAX));
    let deadline = stop_at.clone();
    let live = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            seen.set(seen.get() + 1);
            Duration::from_secs(u64::from(seen.get() >= deadline.get()))
        },
    );
    let mut theory = Theory::with_allowance(budget(), &live, Some(10_000)).unwrap();
    stop_at.set(calls.get() + 2);
    assert!(matches!(
        theory.member(),
        Err(Error::Construction(NfaError::Stopped(_)))
    ));
}

#[test]
fn funded_certificate_does_not_increase_producer_search_limit() {
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    assert!(matches!(
        super::super::stab_lazy::checked_membership_word(
            &system,
            0,
            NfaBudget::new(200_000, 800_000, 1),
            &control()
        ),
        Err(NfaError::Incomplete {
            bound: crate::engine::nfa::NfaBound::Work,
            ..
        })
    ));
    let ((word, _, cert), usage) =
        super::super::stab_lazy::memberships_measured(&system, 0, budget(), &control(), false)
            .unwrap();
    assert!(word.is_none());
    assert!(usage.emission > 0);
    assert!(matches!(
        super::super::stab_lazy::checked_membership_word(&system, 0, budget(), &control()),
        Ok(super::super::stab_lazy::MembershipDecision::Empty(_))
    ));
    verify_with_allowance(
        &system,
        0,
        cert.unwrap(),
        budget(),
        &control(),
        Some(usage.remaining().unwrap()),
    )
    .unwrap();
}

#[test]
fn producer_funds_a_checker_that_exceeds_its_search_budget() {
    let system = input(&format!(
        "(assert (str.in_re x (str.to_re \"a{}\"))) (assert (str.in_re x (str.to_re \"b{}\")))",
        "c".repeat(10),
        "c".repeat(10),
    ));
    let ((_, _, cert), usage) =
        super::super::stab_lazy::memberships_measured(&system, 0, budget(), &control(), false)
            .unwrap();
    let work = verify(&system, 0, cert.unwrap(), budget(), &control())
        .unwrap()
        .work;
    let limit = usage.producer * 2;
    assert!(work > limit);
    let bounded = NfaBudget::new(200_000, 800_000, limit);
    assert!(matches!(
        super::super::stab_lazy::checked_membership_word(&system, 0, bounded, &control()),
        Ok(super::super::stab_lazy::MembershipDecision::Empty(_))
    ));
}

#[test]
fn funded_checker_can_still_refuse_an_expensive_closure() {
    let system = input(&format!(
        "(assert (str.in_re x (str.to_re \"a{}\"))) (assert (str.in_re x (str.to_re \"b{}\")))",
        "c".repeat(40),
        "c".repeat(40),
    ));
    assert!(matches!(
        super::super::stab_lazy::checked_membership_word(
            &system,
            0,
            NfaBudget::new(200_000, 800_000, 400),
            &control()
        ),
        Ok(super::super::stab_lazy::MembershipDecision::Refused(
            Failure::Budget {
                bound: crate::engine::nfa::NfaBound::Work,
                ..
            }
        ))
    ));
}

#[test]
fn emission_receipt_includes_its_initialization_and_every_copied_id() {
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    let ((_, _, cert), usage) =
        super::super::stab_lazy::memberships_measured(&system, 0, budget(), &control(), false)
            .unwrap();
    let cert = cert.unwrap();
    let ids: usize = cert
        .members
        .iter()
        .map(|tuple| tuple.positive.len() + tuple.negative.iter().map(Vec::len).sum::<usize>())
        .sum();
    let words: usize = cert.words.iter().map(Vec::len).sum();
    assert_eq!(
        usage.emission,
        1 + u64::try_from(ids + words + cert.terms.len()).unwrap()
    );
}

#[test]
fn allowance_profile() {
    let Ok(manifest) = std::env::var("STRSTAB_ALLOWANCE_MANIFEST") else {
        return;
    };
    let mut report = String::from("label\tvariable\tproducer\temission\tchecker\n");
    for row in std::fs::read_to_string(manifest).unwrap().lines().skip(1) {
        let columns: Vec<_> = row.split('\t').collect();
        let text = std::fs::read_to_string(columns[1]).unwrap();
        let system = super::super::stab_reader::read_text(&text).unwrap();
        for variable in 0..system.nvars {
            let live = control();
            let result = super::super::stab_lazy::memberships_measured(
                &system,
                variable,
                budget(),
                &live,
                false,
            );
            match result {
                Ok(((None, _, Some(cert)), usage)) => {
                    match verify(&system, variable, cert, budget(), &live) {
                        Ok(checked) => report.push_str(&format!(
                            "{}\t{variable}\t{}\t{}\t{}\n",
                            columns[0], usage.producer, usage.emission, checked.work,
                        )),
                        Err(error) => report.push_str(&format!(
                            "{}\t{variable}\t{}\t{}\t{error:?}\n",
                            columns[0], usage.producer, usage.emission,
                        )),
                    }
                }
                other => report.push_str(&format!("{}\t{variable}\t{other:?}\n", columns[0])),
            }
        }
    }
    std::fs::write(std::env::var("STRSTAB_ALLOWANCE_OUT").unwrap(), report).unwrap();
}

#[test]
fn original_checker_allowance_is_retained_as_a_floor() {
    let system = input(&format!(
        "(assert (str.in_re x (str.to_re \"a{}\"))) (assert (str.in_re x (str.to_re \"b{}\")))",
        "c".repeat(40),
        "c".repeat(40),
    ));
    let cert = certificate(&system);
    let bounded = NfaBudget::new(200_000, 800_000, 1_000);
    verify_with_allowance(&system, 0, cert, bounded, &control(), Some(0)).unwrap();
    assert!(matches!(
        super::super::stab_lazy::checked_membership_word(&system, 0, bounded, &control()),
        Ok(super::super::stab_lazy::MembershipDecision::Empty(_))
    ));
}

#[test]
fn work_meters_ignore_only_build_work_exhaustion() {
    use super::super::stab_cert_terms::combine_work;
    use crate::engine::nfa::{NfaBound, NfaInvalid, NfaOperation};
    let work = NfaError::Incomplete {
        operation: NfaOperation::Build,
        bound: NfaBound::Work,
    };
    assert_eq!(combine_work(Err(work), Ok(())), Ok(()));
    assert_eq!(combine_work(Ok(()), Err(work)), Ok(()));
    assert_eq!(combine_work(Err(work), Err(work)), Err(work));
    assert_eq!(combine_work(Ok(()), Ok(())), Ok(()));
    for error in [
        NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::States,
        },
        NfaError::Incomplete {
            operation: NfaOperation::Build,
            bound: NfaBound::Edges,
        },
        NfaError::Incomplete {
            operation: NfaOperation::Membership,
            bound: NfaBound::Work,
        },
        NfaError::Invalid(NfaInvalid::SizeOverflow),
        NfaError::Stopped(crate::check_control::StopReason::Cancelled),
    ] {
        for other in [Ok(()), Err(work)] {
            assert_eq!(combine_work(Err(error), other), Err(error));
            assert_eq!(combine_work(other, Err(error)), Err(error));
        }
    }
}
