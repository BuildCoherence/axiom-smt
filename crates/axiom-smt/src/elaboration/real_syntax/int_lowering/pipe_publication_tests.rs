use super::*;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader};
use std::cell::Cell;
use std::rc::Rc;

fn clauses(text: &str) -> Vec<Vec<SExpr>> {
    let mut reader = SExprReader::new("test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(vec![form]);
    }
    result
}

#[test]
fn relaxation_binding_refusal_survives_refinement_and_backend_policy() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let lemmas = clauses("true");
    for default in [false, true] {
        for lemmas in [None, Some(lemmas.as_slice())] {
            let called = Cell::new(0);
            let binding = |_: &Originals, _: &CheckControl| {
                called.set(called.get() + 1);
                Err(Failure::Refused(Refusal::RelaxationBinding {
                    reason: "originals differ".into(),
                }))
            };
            let row = run_mode(
                &mut source.as_bytes(),
                "test",
                RealSyntaxLogic::QfLia,
                Rc::new(CheckControl::new(&CheckLimits::default())),
                Limits::corpus(),
                default,
                None,
                Some(&binding),
                lemmas,
            );
            if cfg!(feature = "certify") && default {
                // The compile-time publication guard rejects an unchecked backend
                // result before an accepting or refusing relaxation binding runs.
                assert_eq!(called.get(), 0);
                assert_eq!(
                    row.outcome,
                    Outcome::Defect("uncertified integer UNSAT in certifying route".into())
                );
            } else {
                assert_eq!(called.get(), 1);
                assert!(matches!(
                    row.outcome,
                    Outcome::Refused(Refusal::RelaxationBinding { .. })
                ));
            }
        }
    }
}

#[test]
fn refinement_and_relaxation_bindings_both_accept_before_unsat() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let lemmas = clauses("(distinct x 0)");
    for default in [false, true] {
        let called = Cell::new(0);
        let binding = |originals: &Originals, _: &CheckControl| {
            assert_eq!(originals.roots.len(), 1);
            called.set(called.get() + 1);
            Ok(())
        };
        let mut observation = CoreObservation::default();
        let row = run_mode(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
            default,
            Some(&mut observation),
            Some(&binding),
            Some(&lemmas),
        );
        if cfg!(feature = "certify") && default {
            assert_eq!(
                row.outcome,
                Outcome::Defect("uncertified integer UNSAT in certifying route".into())
            );
            assert_eq!(called.get(), 0);
            assert!(!observation.checked_unsat);
        } else {
            assert_eq!(row.outcome, Outcome::Unsat);
            assert_eq!(called.get(), 1);
            assert_eq!(observation.checked_unsat, !default);
        }
    }
}

#[test]
fn relaxation_binding_does_not_bypass_refinement_preparation() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert false)(check-sat)";
    let lemmas = clauses("(= missing 0)");
    let called = Cell::new(false);
    let binding = |_: &Originals, _: &CheckControl| {
        called.set(true);
        Ok(())
    };
    let row = run_mode(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        Rc::new(CheckControl::new(&CheckLimits::default())),
        Limits::corpus(),
        false,
        None,
        Some(&binding),
        Some(&lemmas),
    );
    assert!(!matches!(row.outcome, Outcome::Unsat));
    assert!(!called.get());
}

#[test]
fn refinement_reports_only_the_backend_earned_level() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    for required in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Full] {
        let (row, level) = run_refinement(
            &mut source.as_bytes(),
            RealSyntaxLogic::QfLia,
            &[],
            Rc::new(CheckControl::new(&CheckLimits::default())),
            required,
        );
        assert_eq!(row.outcome, Outcome::Unsat);
        let earned = if cfg!(feature = "certify") || required != UnsatEvidenceLevel::Trusted {
            UnsatEvidenceLevel::Lemma
        } else {
            UnsatEvidenceLevel::Trusted
        };
        assert_eq!(level, Some(earned));
    }
}

#[test]
fn rewritten_unsat_observes_every_clock_stop_before_publication() {
    use std::time::Duration;

    let source = "(set-logic QF_LIA)(declare-const b Bool)\
                  (assert (= (ite b 1 2) 9))(check-sat)";
    let run = |stop_at: Option<usize>| {
        let calls = Rc::new(Cell::new(0usize));
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            {
                let calls = calls.clone();
                move || {
                    let call = calls.get() + 1;
                    calls.set(call);
                    if stop_at.is_some_and(|stop| call >= stop) {
                        Duration::from_secs(2)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        ));
        let session = super::super::RewriteSession::new();
        let row = run_script(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            control,
            Limits::corpus(),
            &session,
        );
        (row, calls.get())
    };
    let (row, clock_calls) = run(None);
    assert_eq!(row.outcome, Outcome::Unsat);
    assert!(clock_calls > 0);
    for stop_at in 1..=clock_calls {
        let (row, observed) = run(Some(stop_at));
        assert!(
            !matches!(row.outcome, Outcome::Unsat),
            "clock stop {stop_at}/{clock_calls}, observed {observed}: {:?}",
            row.outcome
        );
        if stop_at == clock_calls {
            assert_eq!(observed, clock_calls);
            assert_eq!(row.outcome, Outcome::Stopped(StopReason::TimedOut));
            assert_ne!(row.raw_answer, "unsat");
        }
    }
}

#[test]
#[ignore]
fn arithmetic_preparation_fixed_work_probe() {
    let path = std::env::var("ARITHMETIC_PROBE_INPUT").expect("ARITHMETIC_PROBE_INPUT");
    assert!(std::path::Path::new(&path).is_absolute());
    let input = std::fs::read_to_string(path).expect("arithmetic probe input");
    let sources: Vec<_> = input
        .split("(reset)")
        .map(str::trim)
        .filter(|source| !source.is_empty())
        .collect();
    assert_eq!(sources.len(), 3);
    let reuse = match std::env::var("ARITHMETIC_PROBE_REUSE").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => panic!("ARITHMETIC_PROBE_REUSE must be 0 or 1"),
    };
    let count = |name| {
        std::env::var(name)
            .expect(name)
            .parse::<usize>()
            .expect(name)
    };
    let branches = count("ARITHMETIC_PROBE_BRANCHES");
    let pivots = count("ARITHMETIC_PROBE_PIVOTS");
    assert!(branches < usize::MAX && pivots < usize::MAX);
    let work = std::env::var("ARITHMETIC_PROBE_WORK")
        .ok()
        .map(|value| value.parse::<usize>().expect("ARITHMETIC_PROBE_WORK"));
    let limits = Limits {
        branches,
        pivots,
        ..Limits::corpus()
    };
    let check_limits = CheckLimits::default();
    assert!(check_limits.timeout.is_none());
    let mut preparation = super::super::IncrementalPreparation::new();
    let mut previous = None;
    for (index, source) in sources.into_iter().enumerate() {
        if !reuse {
            preparation = super::super::IncrementalPreparation::new();
        }
        let control = CheckControl::new(&check_limits);
        let control = Rc::new(match work {
            Some(work) => control.within_work(work),
            None => control,
        });
        let row = run_mode_with_full(
            &mut source.as_bytes(),
            "probe",
            RealSyntaxLogic::QfLia,
            control,
            limits,
            true,
            None,
            None,
            None,
            None,
            None,
            Some(IncrementalCheck {
                previous: previous.as_ref(),
                preparation: &mut preparation,
            }),
            IntegerSearch::Ordinary,
        );
        if index < 2 {
            assert_eq!(
                row.outcome,
                Outcome::CheckedSat,
                "source {index}, branches {branches}, pivots {pivots}, reuse {reuse}: {}",
                row.model_verdict
            );
        } else {
            assert!(
                matches!(
                    &row.outcome,
                    Outcome::Incomplete { .. } | Outcome::Stopped(_)
                ),
                "source {index}, branches {branches}, pivots {pivots}, reuse {reuse}: {:?}; {}",
                row.outcome,
                row.model_verdict
            );
        }
        previous = row.model;
    }
}

#[test]
fn reused_relaxations_bind_the_current_source_before_unsat() {
    let mut preparation = super::super::IncrementalPreparation::new();
    let control = || Rc::new(CheckControl::new(&CheckLimits::default()));
    let seed = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let row = run_relaxation_with_preparation(
        &mut seed.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control(),
        Limits::corpus(),
        None,
        Some(&mut preparation),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    let called = Cell::new(0);
    let binding = |_: &Originals, _: &CheckControl| {
        called.set(called.get() + 1);
        Err(Failure::Refused(Refusal::RelaxationBinding {
            reason: "originals differ".into(),
        }))
    };
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert false)(check-sat)";
    let row = run_relaxation_with_preparation(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control(),
        Limits::corpus(),
        Some(&binding),
        Some(&mut preparation),
    );
    assert_eq!(called.get(), 1);
    assert!(matches!(
        row.outcome,
        Outcome::Refused(Refusal::RelaxationBinding { .. })
    ));
}

#[test]
fn reused_relaxations_read_current_roots_and_changed_declarations() {
    let mut preparation = super::super::IncrementalPreparation::new();
    for (body, expected) in [
        ("(declare-const x Int)(assert (= x 0))", Outcome::CheckedSat),
        (
            "(declare-const x Int)(assert (= x 0))(assert (= x 1))",
            Outcome::Unsat,
        ),
        (
            "(declare-const x Int)(assert (= x 101))",
            Outcome::CheckedSat,
        ),
        ("(declare-const x Bool)(assert x)", Outcome::CheckedSat),
        (
            "(declare-const x Int)(assert (= x (- 3)))",
            Outcome::CheckedSat,
        ),
    ] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run_relaxation_with_preparation(
            &mut source.as_bytes(),
            "test",
            RealSyntaxLogic::QfLia,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
            None,
            Some(&mut preparation),
        );
        assert_eq!(row.outcome, expected, "{body}");
    }
}
