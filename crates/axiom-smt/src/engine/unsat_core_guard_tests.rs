use super::*;
use crate::check_control::ResourceKind;
use std::cell::Cell;
use std::rc::Rc;

fn all(encoder: &Encoder<'_, SelectorSink>) -> Vec<Lit> {
    encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, s)| s)
        .collect()
}

#[test]
fn ready_rejects_other_capture() {
    let (_session, snapshot, control) = prepared(BASIC);
    let (_other, alien, _) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    assert!(ready(&snapshot, &mut encoder));
    assert!(!ready(&alien, &mut encoder));
}

#[test]
fn invalid_candidate_never_starts_search() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    encoder
        .candidate
        .record_clause(ClauseSource::OriginalAssertion, encoder.local_artifact);
    assert!(encoder
        .solver
        .validate_artifact_admission(&snapshot)
        .is_ok());
    assert!(!ready(&snapshot, &mut encoder));
    let assumptions = all(&encoder);
    let before = encoder.solver.stats().clone();
    assert_eq!(
        search(&snapshot, &mut encoder, &control, &assumptions),
        CoreAnswer::Unknown
    );
    assert_eq!(encoder.solver.stats().decisions, before.decisions);
    assert_eq!(encoder.solver.stats().propagations, before.propagations);
    assert_eq!(encoder.solver.stats().conflicts, before.conflicts);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert_eq!(
        search(&snapshot, &mut encoder, &stopped, &assumptions),
        CoreAnswer::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn terminal_rechecks_candidate_after_success() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = all(&encoder);
    let result = encoder.solver.solve(&assumptions, &mut || false);
    assert_eq!(result, SolveResult::Unsat);
    encoder
        .candidate
        .record_clause(ClauseSource::OriginalAssertion, encoder.local_artifact);
    assert_eq!(
        finish_search(&snapshot, &mut encoder, &control, &assumptions, result),
        CoreAnswer::Unknown
    );
}

#[test]
fn terminal_refuses_other_assumption_set() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = all(&encoder);
    let result = encoder.solver.solve(&assumptions, &mut || false);
    assert_eq!(result, SolveResult::Unsat);
    let failed = encoder.solver.failed_assumptions()[0];
    let changed: Vec<_> = assumptions
        .iter()
        .copied()
        .filter(|&s| s != failed)
        .collect();
    assert_eq!(
        finish_search(&snapshot, &mut encoder, &control, &changed, result),
        CoreAnswer::Unknown
    );
}

#[test]
fn cancelled_success_has_no_core() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = all(&encoder);
    let result = encoder.solver.solve(&assumptions, &mut || false);
    assert_eq!(result, SolveResult::Unsat);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert_eq!(
        finish_search(&snapshot, &mut encoder, &stopped, &assumptions, result),
        CoreAnswer::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn stopped_preparation_and_encoding_preserve_reason() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert!(matches!(
        prepare(&snapshot, &dag, &named(&snapshot), &stopped),
        Err(CoreAnswer::Stopped(StopReason::Cancelled))
    ));
    let reads = Rc::new(Cell::new(0));
    let seen = Rc::clone(&reads);
    let timed = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            let n = seen.get();
            seen.set(n + 1);
            if n < 2 {
                Duration::ZERO
            } else {
                Duration::from_secs(1)
            }
        },
    );
    assert_eq!(timed.poll(), Ok(()));
    assert!(matches!(
        prepare(&snapshot, &dag, &named(&snapshot), &timed),
        Err(CoreAnswer::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(reads.get(), 3);
}

#[test]
fn search_stop_before_success_has_no_core() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = all(&encoder);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    let before = encoder.solver.stats().propagations;
    assert_eq!(
        search(&snapshot, &mut encoder, &stopped, &assumptions),
        CoreAnswer::Stopped(StopReason::Cancelled)
    );
    assert_eq!(encoder.solver.stats().propagations, before);
}

#[test]
fn encoding_failures_are_typed() {
    assert_eq!(
        encode_failure(EncodeAbort::Certificate),
        CoreAnswer::Unknown
    );
    assert_eq!(encode_failure(EncodeAbort::Projection), CoreAnswer::Unknown);
    assert_eq!(
        encode_failure(EncodeAbort::BooleanBinding),
        CoreAnswer::Unknown
    );
    for reason in [
        StopReason::Cancelled,
        StopReason::TimedOut,
        StopReason::ResourceExhausted(ResourceKind::Steps),
    ] {
        assert_eq!(
            encode_failure(EncodeAbort::Stopped(reason)),
            CoreAnswer::Stopped(reason)
        );
    }
}

#[test]
fn terminal_unknown_has_no_core() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = all(&encoder);
    assert_eq!(
        finish_search(
            &snapshot,
            &mut encoder,
            &control,
            &assumptions,
            SolveResult::Unknown
        ),
        CoreAnswer::Unknown
    );
}

#[test]
fn extra_alien_name_is_refused() {
    let (_session, snapshot, control) = prepared(BASIC);
    let (_other, alien, _) = prepared(BASIC);
    let mut requested = named(&snapshot);
    requested.push(named(&alien)[0]);
    assert_eq!(
        extract(&snapshot, &requested, &control, &mut EngineStats::default()),
        CoreAnswer::Unknown
    );
}

#[test]
fn cancelled_preparation_precedes_name_validation() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert!(matches!(
        prepare(&snapshot, &dag, &[], &stopped),
        Err(CoreAnswer::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn extraction_preserves_preparation_stop() {
    let (_session, snapshot, _) = prepared(BASIC);
    let dag_reads = Rc::new(Cell::new(0));
    let seen = Rc::clone(&dag_reads);
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        cancellation: None,
    };
    let probe = CheckControl::with_test_clock(&limits, move || {
        seen.set(seen.get() + 1);
        Duration::ZERO
    });
    Dag::build(&snapshot, &probe).unwrap();
    let before_preparation = dag_reads.get();
    let reads = Rc::new(Cell::new(0));
    let seen = Rc::clone(&reads);
    let timed = CheckControl::with_test_clock(&limits, move || {
        let n = seen.get();
        seen.set(n + 1);
        if n < before_preparation {
            Duration::ZERO
        } else {
            Duration::from_secs(1)
        }
    });
    assert_eq!(
        extract(
            &snapshot,
            &named(&snapshot),
            &timed,
            &mut EngineStats::default()
        ),
        CoreAnswer::Stopped(StopReason::TimedOut)
    );
    assert_eq!(reads.get(), before_preparation + 1);
}

#[test]
fn every_selector_is_frozen_and_source_ordered() {
    let (_session, snapshot, control) = prepared(BASIC);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut requested = named(&snapshot);
    requested.reverse();
    let encoder = prepare(&snapshot, &dag, &requested, &control).unwrap();
    let ordered = &encoder.solver.certificate.ordered;
    assert_eq!(
        ordered.iter().map(|&(id, _)| id).collect::<Vec<_>>(),
        named(&snapshot)
    );
    assert!(ordered
        .iter()
        .all(|&(_, selector)| encoder.solver.is_frozen(selector.var())));
}
