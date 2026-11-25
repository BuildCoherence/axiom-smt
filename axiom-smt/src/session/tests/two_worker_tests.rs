//! Tests of the check of an admitted query by two checked workers.

use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::sync_channel;
use std::sync::Mutex;
use std::time::Duration;

use super::*;
use crate::certify::TransientSite;
use crate::engine::worker::coordinator::{StopCause, WorkerId};
use crate::model_eval::validate_original_roots;
use crate::query::CancellationToken;

const STACK: usize = 16 << 20;
/// A stack no thread can get.
const NO_STACK: usize = 1 << 62;
const CORPUS_STACK: usize = 256 << 20;
const LEMMA: UnsatEvidenceLevel = UnsatEvidenceLevel::Lemma;

const DECLARATIONS: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)\
    (declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const p Bool)";
const UNSAT: &str = "(assert (or (= a b) (= a c)))(assert (not (= (f a) (f b))))\
    (assert (not (= (f a) (f c))))";
const SAT: &str = "(assert p)(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))";
/// An UNSAT query whose refutation asks the checker for a conflict a test can fault.
const FAULTED: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
    (declare-const p Bool)(assert (distinct (f true) (f false) (f p)))";

type Answer = (
    EngineAnswer<TransientCertificateFailure>,
    Option<UnsatEvidenceLevel>,
    EngineStats,
);

fn session_of(script: &str) -> Session {
    let mut session = Session::new();
    load_script(&mut session, script);
    session
}

fn declared(assertions: &str) -> Session {
    session_of(&format!("{DECLARATIONS}{assertions}"))
}

fn admitted(session: &mut Session) -> PreparedCheck {
    session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap()
}

/// The answer of the session's own check, on a session of its own.
fn own_answer(script: &str) -> Result<CheckStatus, CheckError> {
    session_of(script).check(&[], CheckLimits::default())
}

fn unlimited() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// A worker's run under `control` that shares no lemma.
fn solved(base: &WorkerBase, snapshot: &QuerySnapshot, control: &CheckControl) -> Answer {
    let mut stats = EngineStats::default();
    let mut exchange = LemmaExchange::default();
    let (answer, evidence) =
        solve_checked_from_base(base, snapshot, control, &mut stats, &mut exchange).unwrap();
    (answer, evidence, stats)
}

/// Waits until the run asks the worker to stop and returns why.
fn stop_of(seat: &Seat<'_, SharedLemma>) -> StopCause {
    let give_up = Instant::now() + Duration::from_secs(60);
    loop {
        if let Some(cause) = seat.stop_cause() {
            return cause;
        }
        assert!(Instant::now() < give_up, "the run stopped no worker");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// The session's own decision on `answer`, on a session of its own that holds `script`.
fn own_decision(
    script: &str,
    answer: impl FnOnce(&QuerySnapshot, &CheckControl, &mut EngineStats) -> Answer,
) -> (Session, Result<CheckStatus, CheckError>) {
    let mut session = session_of(script);
    let prepared = admitted(&mut session);
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let mut stats = CheckStats::default();
    let engine = stats.engine.insert(EngineStats::default());
    let (answer, _, _) = answer(&snapshot, &control, engine);
    let decided = session
        .commit_certificate_engine_result(tag, snapshot, control, &mut stats, answer)
        .map_err(CheckError::from);
    (session, decided)
}

fn rebuilds(session: &Session) -> bool {
    matches!(session.backend_health, BackendHealth::Rebuild)
}

#[test]
fn two_workers_answer_as_the_sessions_own_check_and_commit_once() {
    for (assertions, expected) in [(UNSAT, CheckStatus::Unsat), (SAT, CheckStatus::Sat)] {
        let mut session = declared(assertions);
        let (commits, searches) = (session.result_commits, session.search_calls);
        let prepared = admitted(&mut session);
        assert_eq!(
            session.check_prepared_by_workers(prepared, LEMMA, STACK),
            Ok(expected)
        );
        assert_eq!(
            own_answer(&format!("{DECLARATIONS}{assertions}")),
            Ok(expected)
        );
        assert_eq!(session.check_status(), Some(expected));
        assert_eq!(session.result_commits, commits + 1);
        assert_eq!(session.search_calls, searches);
        assert!(session.check_stats().unwrap().engine.is_some());
        assert_eq!(
            session.current_model().is_some(),
            expected == CheckStatus::Sat
        );
        if let Some(model) = session.current_model() {
            validate_original_roots(model).unwrap();
        }
    }
}

#[test]
fn winner_is_decided_by_the_function_the_sessions_own_check_calls() {
    let mut session = declared(UNSAT);
    let prepared = admitted(&mut session);
    assert_eq!(
        session.check_prepared_by_workers(prepared, LEMMA, STACK),
        Ok(CheckStatus::Unsat)
    );
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::CertifiedUnsat(_, UnsatEvidenceLevel::Lemma)
    ));

    // The function rejects an UNSAT answer whose checker accepted no evidence level.
    let mut session = declared(UNSAT);
    let prepared = admitted(&mut session);
    let unchecked = |base: &WorkerBase, snapshot: &QuerySnapshot, _: Seat<'_, SharedLemma>| {
        let (answer, _, stats) = solved(base, snapshot, &unlimited());
        report(answer, None, stats)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, unchecked),
        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    assert!(rebuilds(&session));

    // A certified result can be written only by naming its kind, and a copy of the function
    // would call what the function calls: the entry names none of them.
    let entry = include_str!("two_worker_check.rs");
    assert!(entry.contains("Self::propose_checked_decision("));
    for name in [
        "CertifiedUnsat",
        "TrustedUnsat",
        "propose_engine_decision",
        "propose_engine_answer",
    ] {
        assert!(!entry.contains(name), "the entry names {name}");
    }
}

#[test]
fn workers_certificate_failure_vetoes_and_the_session_answers_as_its_own_check_does() {
    let faulted = |snapshot: &QuerySnapshot, control: &CheckControl, stats: &mut EngineStats| {
        let failed = crate::engine::encode::solve_with_transient_fault(
            snapshot,
            control,
            stats,
            TransientSite::RequestConflict,
        );
        (failed, None, EngineStats::default())
    };
    let (own, expected) = own_decision(FAULTED, faulted);
    assert_eq!(
        expected,
        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    // The failure reaches the session before the peer's answer, and after it was selected.
    for failure_first in [true, false] {
        let mut session = session_of(FAULTED);
        let commits = session.result_commits;
        let prepared = admitted(&mut session);
        let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
            let fails = seat.worker == WorkerId::Second;
            let (answer, evidence, stats) = if fails {
                let mut stats = EngineStats::default();
                let (failed, ..) = faulted(snapshot, &unlimited(), &mut stats);
                (failed, None, stats)
            } else {
                solved(base, snapshot, &unlimited())
            };
            if fails != failure_first {
                stop_of(&seat);
            }
            report(answer, evidence, stats)
        };
        assert_eq!(
            session.check_prepared_by(prepared, LEMMA, STACK, work),
            expected
        );
        assert_eq!(session.check_status(), own.check_status());
        assert_eq!(session.result_commits, commits + 1);
        assert!(session.current_model_handle().is_none());
        assert!(rebuilds(&session) && rebuilds(&own));
    }
}

#[test]
fn losers_late_answer_neither_replaces_nor_extends_the_committed_result() {
    let mut session = declared(UNSAT);
    let commits = session.result_commits;
    let prepared = admitted(&mut session);
    // Each worker's ledger when its run ended: its identity and its rendering.
    let ledgers = Mutex::new([None, None]);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        // Neither worker takes a lemma: each run is the run of a single worker.
        let (answer, evidence, stats) = solved(base, snapshot, &unlimited());
        let EngineAnswer::Unsat(ledger) = &answer else {
            panic!("the query is UNSAT");
        };
        ledger.validate_for(snapshot).unwrap();
        let loses = seat.worker == WorkerId::Second;
        ledgers.lock().unwrap()[usize::from(loses)] =
            Some((ledger.identity(), format!("{ledger:?}")));
        // The loser answers after the run selected its peer's answer and told it to stop.
        if loses {
            stop_of(&seat);
        }
        report(answer, evidence, stats)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, work),
        Ok(CheckStatus::Unsat)
    );
    assert_eq!(session.result_commits, commits + 1);
    let ResultKind::CertifiedUnsat(committed, _) = &session.current_result().unwrap().kind else {
        panic!("a certified UNSAT result");
    };
    let [winner, loser] = ledgers.into_inner().unwrap().map(Option::unwrap);
    assert_eq!(committed.identity(), winner.0);
    assert_eq!(format!("{committed:?}"), winner.1);
    assert_ne!(committed.identity(), loser.0);
}

/// A ladder of `rungs` implications from an asserted first step to a refuted last one. A rung
/// holds because each of its `width` equalities contradicts a disequality of applications,
/// which takes one congruence lemma for each equality.
fn ladder(rungs: usize, width: usize) -> String {
    let mut script = String::from(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const x0 Bool)\
        (assert x0)",
    );
    for rung in 1..=rungs {
        let step = format!("(not x{}) x{rung}", rung - 1);
        script += &format!("(declare-const x{rung} Bool)(declare-const a{rung} U)");
        let mut equalities = String::new();
        for side in 0..width {
            script += &format!("(declare-const b{rung}s{side} U)");
            script += &format!("(assert (or {step} (not (= (f a{rung}) (f b{rung}s{side})))))");
            equalities += &format!(" (= a{rung} b{rung}s{side})");
        }
        script += &format!("(assert (or {step}{equalities}))");
    }
    script + &format!("(assert (not x{rungs}))")
}

/// A control whose clock advances by one second at each read and stops the check at `limit`.
fn limited(limit: u64, reads: &Rc<Cell<u64>>) -> CheckControl {
    let reads = Rc::clone(reads);
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(limit)),
            ..CheckLimits::default()
        },
        move || {
            reads.set(reads.get() + 1);
            Duration::from_secs(reads.get())
        },
    )
}

#[test]
fn unsat_answer_that_needs_its_peers_lemmas_is_certified_by_the_session() {
    let mut session = session_of(&ladder(100, 4));
    let prepared = admitted(&mut session);
    // What the second worker found: the lemmas it took, how many of them its checker accepted
    // and whether its limit stopped it without them.
    let found = Mutex::new(None);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        let Seat {
            worker,
            outbox,
            inbox,
            ..
        } = seat;
        if worker == WorkerId::First {
            // Hands over the lemmas of its own complete run and withholds its answer, so an
            // answer the session publishes is the second worker's.
            let (exported, lemmas) = sync_channel(1 << 16);
            let mut exchange = LemmaExchange::exporting(base, exported);
            let mut stats = EngineStats::default();
            solve_checked_from_base(base, snapshot, &unlimited(), &mut stats, &mut exchange)
                .unwrap();
            drop(exchange);
            for lemma in lemmas.iter() {
                outbox.send(lemma).unwrap();
            }
            return Report::Unknown(UnknownReason::IncompleteReasoning);
        }
        // Every lemma of the peer, taken before the search so that each run below is the same.
        let lemmas: Vec<SharedLemma> = inbox.iter().collect();
        let run = |limit: u64, lemmas: Vec<SharedLemma>| {
            let (relay, inbox) = sync_channel(lemmas.len().max(1));
            for lemma in lemmas {
                relay.send(lemma).unwrap();
            }
            drop(relay);
            let reads = Rc::new(Cell::new(0));
            let mut exchange = LemmaExchange::over(base).with_inbox(inbox);
            let mut stats = EngineStats::default();
            let control = limited(limit, &reads);
            let (answer, evidence) =
                solve_checked_from_base(base, snapshot, &control, &mut stats, &mut exchange)
                    .unwrap();
            (
                (answer, evidence, stats),
                reads.get(),
                exchange.imports().imported,
            )
        };
        let copies = lemmas
            .iter()
            .map(|lemma| SharedLemma::new(lemma.clause().into(), lemma.witness()).unwrap())
            .collect();
        // The limit is the clock reads of the run with the lemmas, and one more.
        let limit = run(u64::MAX, copies).1 + 1;
        let ((alone, ..), ..) = run(limit, Vec::new());
        let stopped = matches!(alone, EngineAnswer::Stopped(StopReason::TimedOut));
        let count = lemmas.len() as u64;
        let ((answer, evidence, stats), _, imported) = run(limit, lemmas);
        *found.lock().unwrap() = Some((count, imported, stopped));
        report(answer, evidence, stats)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, work),
        Ok(CheckStatus::Unsat)
    );
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::CertifiedUnsat(_, UnsatEvidenceLevel::Lemma)
    ));
    let (lemmas, imported, stopped_without) = found.into_inner().unwrap().unwrap();
    assert!(lemmas > 0);
    assert_eq!(imported, lemmas);
    assert!(stopped_without);
}

/// Falsifies the value of an asserted Boolean constant in a SAT answer.
fn falsified(snapshot: &QuerySnapshot, answer: &mut EngineAnswer<TransientCertificateFailure>) {
    let EngineAnswer::Sat(candidate) = answer else {
        panic!("the query is SAT");
    };
    let table = snapshot.term_table();
    let constant = snapshot
        .assertions()
        .iter()
        .map(|assertion| table.find(assertion.term).unwrap())
        .find(|&id| {
            table.node(id).sort == snapshot.bool_sort()
                && matches!(table.node(id).operator, Operator::Apply(_))
                && table.args(id).is_empty()
        })
        .expect("an asserted Boolean constant");
    candidate.set_value_for_test(constant as usize, 0);
}

#[test]
fn workers_model_that_fails_the_original_query_is_never_published() {
    let script = format!("{DECLARATIONS}{SAT}");
    let (_, expected) = own_decision(&script, |snapshot, control, stats| {
        let (mut answer, evidence) = solve_checked(snapshot, control, stats);
        falsified(snapshot, &mut answer);
        (answer, evidence, EngineStats::default())
    });
    assert_eq!(
        expected,
        Err(CheckError::Internal(CheckPhase::OriginalEvaluation))
    );
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        let (mut answer, evidence, stats) = solved(base, snapshot, &unlimited());
        // The peer's valid model arrives after the failed one was judged.
        if seat.worker == WorkerId::First {
            falsified(snapshot, &mut answer);
        } else {
            stop_of(&seat);
        }
        report(answer, evidence, stats)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, work),
        expected
    );
    assert_eq!(session.check_status(), None);
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
}

#[test]
fn check_no_worker_answers_is_unknown_for_the_first_reason_a_worker_gave() {
    let incomplete = UnknownReason::IncompleteReasoning;
    let timed_out = UnknownReason::Stopped(StopReason::TimedOut);
    for reasons in [[timed_out, incomplete], [incomplete, timed_out]] {
        let mut session = declared(UNSAT);
        let prepared = admitted(&mut session);
        let work = |_: &WorkerBase, _: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
            Report::Unknown(reasons[usize::from(seat.worker == WorkerId::Second)])
        };
        assert_eq!(
            session.check_prepared_by(prepared, LEMMA, STACK, work),
            Ok(CheckStatus::Unknown(reasons[0]))
        );
    }
    let stopped = |reason| NoAnswer::Stopped(StopCause::PeerExited, reason);
    let cancelled = UnknownReason::Stopped(StopReason::Cancelled);
    assert_eq!(
        unanswered([stopped(Some(cancelled)), NoAnswer::Unknown(timed_out)]),
        timed_out
    );
    assert_eq!(
        unanswered([stopped(Some(cancelled)), stopped(None)]),
        incomplete
    );
}

#[test]
fn workers_answer_is_a_candidate_no_answer_or_a_failure() {
    let reported = |answer| report(answer, None, EngineStats::default());
    assert!(matches!(
        reported(EngineAnswer::Stopped(StopReason::TimedOut)),
        Report::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
    ));
    assert!(matches!(
        reported(EngineAnswer::Incomplete),
        Report::Unknown(UnknownReason::IncompleteReasoning)
    ));
    assert!(matches!(
        reported(EngineAnswer::Rejected(ArtifactError::EmptyProvenance)),
        Report::Failure(Veto::Answer(answer))
            if matches!(*answer, EngineAnswer::Rejected(ArtifactError::EmptyProvenance))
    ));
    assert!(matches!(
        reported(EngineAnswer::CertificateFailure(
            TransientCertificateFailure::MISSING_PAYLOAD
        )),
        Report::Failure(Veto::Answer(answer))
            if matches!(*answer, EngineAnswer::CertificateFailure(_))
    ));
}

#[test]
fn decision_of_the_sessions_function_is_the_verdict_on_a_candidate() {
    let unknown = UnknownReason::IncompleteReasoning;
    let proposed = FinalDecision::Proposed(ProposedResult::new(ResultKind::Unknown(unknown)));
    assert!(matches!(
        validation(Ok(proposed)),
        Validation::Incomplete(UnknownReason::IncompleteReasoning)
    ));
    assert!(matches!(
        validation(Err(ProducerFailure::Stopped(StopReason::Cancelled))),
        Validation::Incomplete(UnknownReason::Stopped(StopReason::Cancelled))
    ));
    assert!(matches!(
        validation(Ok(FinalDecision::CertificateRejected)),
        Validation::Rejected(Veto::Decision(Ok(FinalDecision::CertificateRejected)))
    ));
    let invalid = FinalizeError::Unusable(CheckPhase::Model);
    assert!(matches!(
        validation(Err(ProducerFailure::Invalid(invalid))),
        Validation::Rejected(Veto::Decision(Err(ProducerFailure::Invalid(
            FinalizeError::Unusable(CheckPhase::Model)
        ))))
    ));
}

#[test]
fn check_in_proof_mode_or_asked_for_full_evidence_keeps_one_worker() {
    let runs = AtomicUsize::new(0);
    let counted = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        runs.fetch_add(1, Ordering::Relaxed);
        checked_worker(base, snapshot, seat)
    };
    // The session's own check counts its search; a check with two workers runs two of them.
    let checked = |mut session: Session, prepared: PreparedCheck, requested, workers| {
        let searches = session.search_calls;
        runs.store(0, Ordering::Relaxed);
        let status = session.check_prepared_by(prepared, requested, STACK, counted);
        assert_eq!(runs.load(Ordering::Relaxed), workers);
        assert_eq!(session.search_calls - searches, usize::from(workers == 0));
        status
    };
    for (requested, workers) in [
        (UnsatEvidenceLevel::Trusted, 2),
        (UnsatEvidenceLevel::Lemma, 2),
        (UnsatEvidenceLevel::Full, 0),
    ] {
        let mut session = declared(UNSAT);
        let prepared = admitted(&mut session);
        assert_eq!(
            checked(session, prepared, requested, workers),
            Ok(CheckStatus::Unsat)
        );
    }
    #[cfg(feature = "proofs")]
    {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        load_script(&mut session, &format!("{DECLARATIONS}{UNSAT}"));
        let prepared = admitted(&mut session);
        assert_eq!(checked(session, prepared, LEMMA, 0), Ok(CheckStatus::Unsat));
    }
    // A check that stopped before its query was captured has no query for two workers.
    let token = CancellationToken::new();
    token.cancel();
    let mut session = declared(UNSAT);
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    assert!(prepared.snapshot().is_none());
    let cancelled = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled));
    runs.store(0, Ordering::Relaxed);
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, counted),
        Ok(cancelled)
    );
    assert_eq!(runs.load(Ordering::Relaxed), 0);
}

#[test]
fn check_keeps_one_worker_when_its_base_or_its_threads_cannot_start() {
    let runs = AtomicUsize::new(0);
    let counted = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        runs.fetch_add(1, Ordering::Relaxed);
        checked_worker(base, snapshot, seat)
    };
    // No thread starts.
    let mut session = declared(UNSAT);
    let prepared = admitted(&mut session);
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, NO_STACK, counted),
        Ok(CheckStatus::Unsat)
    );
    assert!(session.check_stats().unwrap().engine.is_some());
    // A test clock stays on its thread.
    let mut session = declared(UNSAT);
    let limits = CheckLimits::default();
    let control = CheckControl::with_test_clock(&limits, || Duration::ZERO);
    let prepared = session
        .prepare_controlled_query_inputs_with_control(&[], limits, control)
        .unwrap();
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, counted),
        Ok(CheckStatus::Unsat)
    );
    // A stop after the capture leaves no base to work on, and the one worker reports the stop.
    let token = CancellationToken::new();
    let mut session = declared(UNSAT);
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    assert!(prepared.snapshot().is_some());
    token.cancel();
    let cancelled = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled));
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, counted),
        Ok(cancelled)
    );
    assert_eq!(runs.load(Ordering::Relaxed), 0);
}

#[test]
fn session_answers_its_next_check_after_a_stop_a_veto_a_failure_and_a_panic() {
    let unsat = format!("{DECLARATIONS}{UNSAT}");
    let next = |mut session: Session, script: &str| {
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            own_answer(script)
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    };

    // The check's own stop while both workers run.
    let token = CancellationToken::new();
    let mut session = session_of(&unsat);
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    let stopping = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        token.cancel();
        assert_eq!(stop_of(&seat), StopCause::ExternalStop);
        checked_worker(base, snapshot, seat)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, stopping),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    );
    next(session, &unsat);

    // A worker's certificate failure.
    let mut session = session_of(FAULTED);
    let prepared = admitted(&mut session);
    let failing = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            return checked_worker(base, snapshot, seat);
        }
        // The fault is met under a control no stop reaches, whichever worker reports first.
        let mut stats = EngineStats::default();
        let failed = crate::engine::encode::solve_with_transient_fault(
            snapshot,
            &unlimited(),
            &mut stats,
            TransientSite::RequestConflict,
        );
        report(failed, None, stats)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, failing),
        Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    next(session, FAULTED);

    // A worker's rejected artifact, which fails the check as it fails the session's own.
    let rejected = || EngineAnswer::Rejected(ArtifactError::EmptyProvenance);
    let (_, expected) = own_decision(&unsat, |_, _, _| (rejected(), None, EngineStats::default()));
    assert_eq!(
        expected,
        Err(CheckError::Internal(CheckPhase::EncodingCheck))
    );
    let mut session = session_of(&unsat);
    let prepared = admitted(&mut session);
    let rejecting = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            return checked_worker(base, snapshot, seat);
        }
        report(rejected(), None, EngineStats::default())
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, rejecting),
        expected
    );
    assert_eq!(session.check_status(), None);
    next(session, &unsat);

    // A worker's panic leaves the entry as a panic of the session's own check would, after
    // both workers were joined.
    let mut session = session_of(&unsat);
    let prepared = admitted(&mut session);
    let panicking = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::Second {
            panic!("a worker's fault");
        }
        checked_worker(base, snapshot, seat)
    };
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        session.check_prepared_by(prepared, LEMMA, STACK, panicking)
    }))
    .expect_err("the check unwinds");
    assert_eq!(unwound.downcast_ref::<&str>(), Some(&"a worker's fault"));
    session.rebuild_after_check_panic().unwrap();
    next(session, &unsat);
}

#[test]
fn entrys_workers_send_and_take_lemmas_over_the_runs_queues() {
    // One rung of four equalities: a worker that runs alone refutes it with four lemmas, which
    // fit a queue of the run.
    const LEMMAS: usize = 4;
    let script = ladder(1, LEMMAS);
    // The lemmas of a worker that runs alone on the admitted query.
    let alone = |prepared: &PreparedCheck| {
        let snapshot = Arc::new(prepared.snapshot().unwrap().clone());
        let base = build_worker_base(Arc::clone(&snapshot), prepared.control().unwrap()).unwrap();
        let (exported, lemmas) = sync_channel(LEMMAS);
        let mut exchange = LemmaExchange::exporting(&base, exported);
        let mut stats = EngineStats::default();
        solve_checked_from_base(&base, &snapshot, &unlimited(), &mut stats, &mut exchange).unwrap();
        drop(exchange);
        lemmas.iter().collect::<Vec<_>>()
    };

    // The first worker is the entry's own, and the second counts what reaches its inbox.
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    assert_eq!(alone(&prepared).len(), LEMMAS);
    let taken = AtomicUsize::new(0);
    let counting = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            return checked_worker(base, snapshot, seat);
        }
        // The wait ends when the peer's run ends and drops its end of the queue.
        taken.fetch_add(seat.inbox.iter().count(), Ordering::Relaxed);
        Report::Unknown(UnknownReason::IncompleteReasoning)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, counting),
        Ok(CheckStatus::Unsat)
    );
    assert_eq!(taken.load(Ordering::Relaxed), LEMMAS);

    // The second worker is the entry's own. Its peer queues the lemmas that refute the query
    // before it starts, so it takes them before its first slice and decides without a decision.
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let lemmas = Mutex::new(alone(&prepared));
    let queued = AtomicUsize::new(0);
    let sending = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            for lemma in lemmas.lock().unwrap().drain(..) {
                seat.outbox.try_send(lemma).unwrap();
                queued.fetch_add(1, Ordering::Release);
            }
            return Report::Unknown(UnknownReason::IncompleteReasoning);
        }
        let give_up = Instant::now() + Duration::from_secs(60);
        while queued.load(Ordering::Acquire) < LEMMAS {
            assert!(Instant::now() < give_up, "the peer queued no lemma");
            std::thread::sleep(Duration::from_millis(1));
        }
        checked_worker(base, snapshot, seat)
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, sending),
        Ok(CheckStatus::Unsat)
    );
    let decisions = |session: &Session| {
        let stats = session.check_stats().unwrap();
        stats.engine.as_ref().unwrap().sat.decisions
    };
    assert_eq!(decisions(&session), 0);
    let mut own = session_of(&script);
    own.check(&[], CheckLimits::default()).unwrap();
    assert!(decisions(&own) > 0);
}

#[test]
fn check_with_two_workers_begins_as_the_sessions_own_check_begins() {
    let runs = AtomicUsize::new(0);
    let parked = AtomicUsize::new(0);
    // A worker that looks for parked remains of an earlier check and gives no answer.
    let idle = |_: &WorkerBase, snapshot: &QuerySnapshot, _: Seat<'_, SharedLemma>| {
        runs.fetch_add(1, Ordering::Relaxed);
        let arena = snapshot.ir_arena().unwrap().read().unwrap();
        parked.fetch_add(usize::from(arena.check_remains_parked()), Ordering::Relaxed);
        Report::Unknown(UnknownReason::IncompleteReasoning)
    };
    // The remains of the check before are freed, and the time of the admission is kept.
    let mut session = declared(UNSAT);
    session.check(&[], CheckLimits::default()).unwrap();
    assert!(session.parked_remains());
    let prepared = admitted(&mut session);
    let prepare_time = prepared.prepare_time;
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, idle),
        Ok(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
    );
    assert_eq!(
        (
            runs.swap(0, Ordering::Relaxed),
            parked.load(Ordering::Relaxed)
        ),
        (2, 0)
    );
    let stats = session.check_stats().unwrap();
    assert_eq!(stats.prepare_time, prepare_time);
    assert!(stats.total_time >= prepare_time);

    // An unusable session runs no worker.
    let mut session = declared(UNSAT);
    let prepared = admitted(&mut session);
    session.backend_health = BackendHealth::Unusable(CheckPhase::Model);
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, idle),
        Err(CheckError::Unusable(CheckPhase::Model))
    );
    // A superseded admission runs no worker.
    let mut session = declared(UNSAT);
    let superseded = admitted(&mut session);
    let _current = admitted(&mut session);
    assert_eq!(
        session.check_prepared_by(superseded, LEMMA, STACK, idle),
        Err(CheckError::Input(SessionError::StaleQuery))
    );
    assert_eq!(runs.load(Ordering::Relaxed), 0);
}

#[test]
#[ignore = "corpus equality audit; ENCODING_INPUT selects one SMT-LIB file"]
fn two_worker_answer_equals_the_sessions_own_on_a_corpus_input() {
    let path = std::env::var("ENCODING_INPUT").unwrap();
    let script = std::fs::read(&path).unwrap();
    // Each check's status, and for a SAT status whether its model satisfies the original roots.
    let answers = |two_workers: bool| {
        let mut session = Session::new();
        let mut reader = SExprReader::new(path.as_str());
        reader.feed(&script).unwrap();
        reader.finish();
        let mut answers = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                let status = if two_workers {
                    session.check_prepared_by_workers(prepared, LEMMA, CORPUS_STACK)
                } else {
                    session.check_prepared(prepared)
                };
                let model = session
                    .current_model()
                    .map(|model| validate_original_roots(model).is_ok());
                answers.push((status.unwrap(), model));
            }
        }
        answers
    };
    let (own, two) = (answers(false), answers(true));
    assert_eq!(own.len(), 1, "{path}");
    assert_eq!(two, own, "{path}");
    let logical = match two[0] {
        (CheckStatus::Sat, Some(true)) => "sat\tmodel-valid",
        (CheckStatus::Unsat, None) => "unsat\tno-model",
        answer => panic!("{path}: {answer:?}"),
    };
    println!("PAIR_RESULT\t{logical}");
}

#[path = "two_worker_contract_tests.rs"]
mod contracts;

mod cleanup_regressions {
    use super::*;
    use crate::engine::worker::scoped::with_second_stack;

    #[test]
    fn partial_start_checked_rejection_does_not_fallback_or_commit() {
        let mut session = declared(UNSAT);
        let prepared = admitted(&mut session);
        let commits = session.result_commits;
        let status = with_second_stack(NO_STACK, || {
            session.check_prepared_by(prepared, LEMMA, STACK, |_, _, _| {
                report(
                    EngineAnswer::Rejected(ArtifactError::EmptyProvenance),
                    None,
                    EngineStats::default(),
                )
            })
        });
        assert!(matches!(status, Err(CheckError::Internal(_))), "{status:?}");
        assert_eq!(session.result_commits, commits);
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn partial_start_worker_unwinding_resumes_without_fallback_or_commit() {
        let mut session = declared(UNSAT);
        let prepared = admitted(&mut session);
        let commits = session.result_commits;
        let result = catch_unwind(AssertUnwindSafe(|| {
            with_second_stack(NO_STACK, || {
                session.check_prepared_by(prepared, LEMMA, STACK, |_, _, _| {
                    panic!("started worker failure")
                })
            })
        }));
        let payload = result.unwrap_err();
        assert_eq!(
            payload.downcast_ref::<&str>(),
            Some(&"started worker failure")
        );
        assert_eq!(session.result_commits, commits);
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn partial_start_without_worker_failure_falls_back_to_one_check() {
        let mut session = declared(UNSAT);
        let prepared = admitted(&mut session);
        let commits = session.result_commits;
        let started = AtomicUsize::new(0);
        let status = with_second_stack(NO_STACK, || {
            session.check_prepared_by(prepared, LEMMA, STACK, |_, _, seat| {
                started.fetch_add(1, Ordering::SeqCst);
                assert_eq!(stop_of(&seat), StopCause::CheckFailed);
                Report::Unknown(UnknownReason::IncompleteReasoning)
            })
        });
        assert_eq!(started.load(Ordering::SeqCst), 1);
        assert_eq!(status, Ok(CheckStatus::Unsat));
        assert_eq!(session.result_commits, commits + 1);
    }
}
