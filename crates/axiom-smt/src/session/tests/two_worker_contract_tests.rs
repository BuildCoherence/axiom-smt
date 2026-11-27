//! Tests of what a two-worker check owes its session, with real checked workers under the run.
//!
//! A worker here runs the checked search of the check's base over its ends of the run's queues,
//! as the entry's own worker does. A test may order the workers' starts and hold a report back.

use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{Receiver, SyncSender, TrySendError};
use std::sync::{Barrier, Weak};

use super::*;
use crate::engine::worker::coordinator::Refusal;
use crate::engine::worker::exchange::{ExchangeCounts, ImportCounts, SharedLiteral};
use crate::query::TermTable;

const INCOMPLETE: UnknownReason = UnknownReason::IncompleteReasoning;
const CANCELLED: CheckStatus = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled));

/// `x` ranges over four constants that the query cannot tell apart, and equals none of them.
const SYMMETRIC_UNSAT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)\
    (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)\
    (declare-const x U)(assert (or (= x a) (= x b) (= x c) (= x d)))\
    (assert (not (= (f x) (f a))))(assert (not (= (f x) (f b))))\
    (assert (not (= (f x) (f c))))(assert (not (= (f x) (f d))))";
/// `x` and `y` range over four constants that the query cannot tell apart, and differ.
const SYMMETRIC_SAT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)\
    (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)\
    (declare-const x U)(declare-const y U)(assert (or (= x a) (= x b) (= x c) (= x d)))\
    (assert (or (= y a) (= y b) (= y c) (= y d)))(assert (not (= (f x) (f y))))";

/// Whether the second worker takes the members of an orbit in an order of its own.
fn orders_differ() -> bool {
    other_member_order(LemmaExchange::default()).1
}

/// Takes the seat's ends of the run's queues and leaves the seat whole. The seat keeps a handle
/// of its outbox, so the peer's inbox stays open until the worker's body returns.
fn ends_of(seat: &mut Seat<'_, SharedLemma>) -> (SyncSender<SharedLemma>, Receiver<SharedLemma>) {
    let (_, closed) = sync_channel(1);
    (
        seat.outbox.clone(),
        std::mem::replace(&mut seat.inbox, closed),
    )
}

fn place(worker: WorkerId) -> usize {
    usize::from(worker == WorkerId::Second)
}

fn peer(worker: WorkerId) -> WorkerId {
    match worker {
        WorkerId::First => WorkerId::Second,
        WorkerId::Second => WorkerId::First,
    }
}

/// What one checked run counted and how it ended.
#[derive(Clone, Debug, Default)]
struct Tally {
    counts: ExchangeCounts,
    imports: ImportCounts,
    /// Every counter of the SAT core.
    sat: String,
    conflicts: u64,
    decisions: u64,
    variables: u64,
    restrictions: u64,
    stopped: bool,
    /// The identity of the ledger of an UNSAT answer.
    ledger: Option<String>,
}

type Tallies = Mutex<[Option<Tally>; 2]>;

/// One checked run of the base under `control`, with its answer and what it counted.
fn counted_run(
    base: &WorkerBase,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    mut exchange: LemmaExchange,
) -> (Answer, Tally) {
    let mut stats = EngineStats::default();
    let (answer, evidence) =
        solve_checked_from_base(base, snapshot, control, &mut stats, &mut exchange).unwrap();
    let tally = Tally {
        counts: exchange.counts(),
        imports: exchange.imports(),
        sat: format!("{:?}", stats.sat),
        conflicts: stats.sat.conflicts,
        decisions: stats.sat.decisions,
        variables: stats.vars,
        restrictions: stats.symmetry_clauses,
        stopped: matches!(answer, EngineAnswer::Stopped(_)),
        ledger: match &answer {
            EngineAnswer::Unsat(ledger) => Some(format!("{:?}", ledger.identity())),
            _ => None,
        },
    };
    ((answer, evidence, stats), tally)
}

/// The run of the entry's own worker on its seat, counted.
fn counted_worker(
    base: &WorkerBase,
    snapshot: &QuerySnapshot,
    seat: &mut Seat<'_, SharedLemma>,
    tallies: &Tallies,
) -> Report<SessionCheck> {
    let (outbox, inbox) = ends_of(seat);
    let exchange = worker_exchange(base, seat.worker, outbox, inbox);
    let ((answer, evidence, stats), tally) = counted_run(base, snapshot, seat.control, exchange);
    tallies.lock().unwrap()[place(seat.worker)] = Some(tally);
    report(answer, evidence, stats)
}

fn tallied(tallies: Tallies) -> [Tally; 2] {
    tallies
        .into_inner()
        .unwrap()
        .map(|tally| tally.expect("the worker ran"))
}

/// The lemmas `worker` sends when it runs alone, and what that run counted.
fn alone(
    base: &WorkerBase,
    snapshot: &QuerySnapshot,
    worker: WorkerId,
) -> (Vec<SharedLemma>, Tally) {
    let (outbox, sent) = sync_channel(1 << 12);
    let (_, nothing) = sync_channel(1);
    let exchange = worker_exchange(base, worker, outbox, nothing);
    let (_, tally) = counted_run(base, snapshot, &unlimited(), exchange);
    (sent.try_iter().collect(), tally)
}

fn copy(lemma: &SharedLemma) -> SharedLemma {
    SharedLemma::new(lemma.clause().into(), lemma.witness()).unwrap()
}

/// The lemma with its clause rewritten and its witness kept.
fn recrafted(lemma: &SharedLemma, craft: impl FnOnce(&mut Vec<SharedLiteral>)) -> SharedLemma {
    let mut clause = lemma.clause().to_vec();
    craft(&mut clause);
    SharedLemma::new(clause.into(), lemma.witness()).unwrap()
}

/// The one literal a lemma of a congruence denies, asserted.
fn premise(lemma: &SharedLemma) -> SharedLiteral {
    let mut denied = lemma.clause().iter().filter(|literal| literal.negated);
    let (Some(literal), None) = (denied.next(), denied.next()) else {
        panic!("the lemma denies one equality: {:?}", lemma.clause());
    };
    SharedLiteral {
        atom: literal.atom,
        negated: false,
    }
}

/// Packets that no worker may admit, made from two genuine lemmas of the receiver's base and one
/// of another session, and whether the receiver's checker judges each or its exchange drops it
/// before. In order: the clause as a sender with a permuted numbering writes it; as a sender whose
/// numbers collide writes it; with one literal of the wrong polarity; without one of its literals;
/// two equalities of the query asserted together, which the theory does not entail; a clause
/// over an atom the receiver's base does not have; a lemma over such atoms alone.
fn invalid_packets(lemmas: &[SharedLemma], alien: &SharedLemma) -> Vec<(SharedLemma, bool)> {
    let (first, second) = (&lemmas[0], &lemmas[1]);
    let permuted = recrafted(first, |clause| {
        let atoms: Vec<_> = clause.iter().map(|literal| literal.atom).collect();
        for (index, literal) in clause.iter_mut().enumerate() {
            literal.atom = atoms[(index + 1) % atoms.len()];
        }
    });
    let colliding = recrafted(first, |clause| {
        let atom = clause[0].atom;
        for literal in clause {
            literal.atom = atom;
        }
    });
    let flipped = recrafted(first, |clause| clause[0].negated ^= true);
    let unguarded = recrafted(first, |clause| {
        clause.pop();
    });
    let of_the_query =
        SharedLemma::new(Box::new([premise(first), premise(second)]), first.witness()).unwrap();
    let over_an_alien_atom = recrafted(first, |clause| clause[0].atom = alien.clause()[0].atom);
    vec![
        (permuted, true),
        (colliding, true),
        (flipped, true),
        (unguarded, true),
        (of_the_query, true),
        (over_an_alien_atom, false),
        (copy(alien), false),
    ]
}

fn wait_for(flag: &AtomicBool) {
    let give_up = Instant::now() + Duration::from_secs(60);
    while !flag.load(Ordering::Acquire) {
        assert!(Instant::now() < give_up, "the peer never got there");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// Admits the check of one check command.
fn admitted_by(session: &mut Session, command: &str) -> PreparedCheck {
    let mut reader = SExprReader::new("two-workers.smt2");
    reader.feed(command.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("the reader holds the command");
    };
    let outcome = execute(session, form, CheckLimits::default()).unwrap();
    let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
        panic!("the command asks for a check");
    };
    prepared
}

/// The lemmas one worker sends alone on the admitted query.
fn lemmas_of(prepared: &PreparedCheck) -> Vec<SharedLemma> {
    let snapshot = Arc::new(prepared.snapshot().unwrap().clone());
    let base = build_worker_base(Arc::clone(&snapshot), prepared.control().unwrap()).unwrap();
    alone(&base, &snapshot, WorkerId::First).0
}

fn committed_ledger(session: &Session) -> Option<String> {
    match &session.current_result()?.kind {
        ResultKind::CertifiedUnsat(ledger, UnsatEvidenceLevel::Lemma) => {
            Some(format!("{:?}", ledger.identity()))
        }
        _ => None,
    }
}

/// The check answered as the session's own check answers `script` on a session of its own: the
/// same status, for SAT a model the original query accepts, for UNSAT a certified result.
fn assert_fresh(session: &Session, answered: Result<CheckStatus, CheckError>, script: &str) {
    let fresh = own_answer(script);
    assert_eq!(answered, fresh, "{script}");
    match fresh {
        Ok(CheckStatus::Sat) => validate_original_roots(session.current_model().unwrap()).unwrap(),
        Ok(CheckStatus::Unsat) => assert!(committed_ledger(session).is_some(), "{script}"),
        other => panic!("the fresh check decides {script}: {other:?}"),
    }
}

/// One worker runs its whole search first and holds its report until the run stops it; its peer
/// starts when that search has ended, so the answer the session publishes is the peer's.
fn check_with_a_producer(
    session: &mut Session,
    prepared: PreparedCheck,
    producer: WorkerId,
) -> (Result<CheckStatus, CheckError>, [Tally; 2]) {
    let tallies = Tallies::default();
    let ended = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == producer {
            let reported = counted_worker(base, snapshot, &mut seat, &tallies);
            ended.store(true, Ordering::Release);
            stop_of(&seat);
            reported
        } else {
            wait_for(&ended);
            counted_worker(base, snapshot, &mut seat, &tallies)
        }
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    (answered, tallied(tallies))
}

#[test]
fn lemmas_of_a_real_worker_whose_search_has_ended_decide_its_real_peers_search() {
    let script = ladder(1, 8);
    for producer in WorkerId::BOTH {
        let mut session = session_of(&script);
        let prepared = admitted(&mut session);
        let (answered, tallies) = check_with_a_producer(&mut session, prepared, producer);
        assert_fresh(&session, answered, &script);
        let (produced, consumed) = (&tallies[place(producer)], &tallies[place(peer(producer))]);
        // Every lemma of the producer fits the run's queue and reaches the peer.
        assert_eq!((produced.counts.sent, produced.counts.full), (8, 0));
        assert_eq!(
            consumed.imports,
            ImportCounts {
                imported: 8,
                ..ImportCounts::default()
            }
        );
        // The peer decides on the lemmas alone, where the producer had to search.
        assert_eq!(consumed.decisions, 0);
        assert!(produced.decisions > 0);
        // The producer's search had ended: its inbox was closed, and the peer sent nothing.
        assert_eq!(consumed.counts, ExchangeCounts::default());
        assert_eq!(committed_ledger(&session), consumed.ledger);
        assert_ne!(committed_ledger(&session), produced.ledger);
    }
}

#[test]
fn two_real_workers_take_each_others_lemmas_while_both_search() {
    let script = ladder(200, 4);
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let together = Barrier::new(2);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        together.wait();
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let tallies = tallied(tallies);
    let committed = committed_ledger(&session);
    let winner = tallies
        .iter()
        .find(|tally| tally.ledger == committed)
        .expect("a worker's answer is the committed one");
    // A lemma of one search was taken by the other, and the winner's checker refused none of
    // its peer's.
    assert!(tallies.iter().any(|tally| tally.imports.imported > 0));
    assert!(winner.counts.sent > 0);
    assert_eq!((winner.imports.refused, winner.imports.foreign), (0, 0));
}

#[test]
fn invalid_packets_before_a_real_workers_first_slice_leave_its_run_as_it_is_without_them() {
    let script = ladder(1, 8);
    let alien = lemmas_of(&admitted(&mut session_of(&script))).remove(0);
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let queued = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            let (lemmas, without) = alone(base, snapshot, WorkerId::Second);
            for (packet, _) in invalid_packets(&lemmas, &alien) {
                seat.outbox.try_send(packet).unwrap();
            }
            tallies.lock().unwrap()[0] = Some(without);
            queued.store(true, Ordering::Release);
            return Report::Unknown(INCOMPLETE);
        }
        wait_for(&queued);
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let [without, with] = tallied(tallies);
    assert_eq!(
        with.imports,
        ImportCounts {
            imported: 0,
            refused: 5,
            foreign: 2,
        }
    );
    // The search is the search without the packets, counter by counter.
    assert_eq!(with.sat, without.sat);
    assert_eq!(with.variables, without.variables);
    assert_eq!(committed_ledger(&session), with.ledger);
}

#[test]
fn invalid_packets_in_the_middle_of_a_real_workers_search_are_dropped_and_its_answer_stands() {
    let script = ladder(200, 4);
    let alien = lemmas_of(&admitted(&mut session_of(&script))).remove(0);
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let full = AtomicBool::new(false);
    // How many packets the queue held before the peer started, how many were sent in all, and
    // which packets of a cycle the receiver's checker judges.
    let fed = Mutex::new((0, 0, Vec::new()));
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            let (lemmas, without) = alone(base, snapshot, WorkerId::Second);
            tallies.lock().unwrap()[0] = Some(without);
            let packets = invalid_packets(&lemmas, &alien);
            let packet = |sent: usize| copy(&packets[sent % packets.len()].0);
            let mut sent = 0;
            // Fills the queue, then keeps it full for as long as the peer's search takes from it.
            loop {
                match seat.outbox.try_send(packet(sent)) {
                    Ok(()) => sent += 1,
                    Err(TrySendError::Full(_)) => break,
                    Err(TrySendError::Disconnected(_)) => panic!("the peer has not started"),
                }
            }
            let queue = sent;
            full.store(true, Ordering::Release);
            while seat.outbox.send(packet(sent)).is_ok() {
                sent += 1;
            }
            let judged = packets.iter().map(|(_, judged)| *judged).collect();
            *fed.lock().unwrap() = (queue, sent, judged);
            return Report::Unknown(INCOMPLETE);
        }
        wait_for(&full);
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let [without, with] = tallied(tallies);
    let (queue, sent, cycle) = fed.into_inner().unwrap();
    let taken = (with.imports.refused + with.imports.foreign) as usize;
    // The worker took more than the queue held at its start: it took packets at polls of its
    // search. It took them in the order they were sent, and at most a queue of them was left.
    assert!(
        taken > queue,
        "{taken} of {sent} taken, {queue} queued at the start"
    );
    assert!(taken <= sent && sent <= taken + queue);
    let judged = (0..taken).filter(|sent| cycle[sent % cycle.len()]).count();
    assert_eq!(
        with.imports,
        ImportCounts {
            imported: 0,
            refused: judged as u64,
            foreign: (taken - judged) as u64,
        }
    );
    // No packet gave the worker a variable, and its checker went on accepting its own lemmas:
    // the session certified the answer of that stream.
    assert_eq!(with.variables, without.variables);
    assert!(with.counts.sent + with.counts.full > 0);
    assert_eq!(committed_ledger(&session), with.ledger);
}

#[test]
fn real_search_that_ends_unknown_at_its_own_limit_does_not_defeat_its_peers_answer() {
    let script = ladder(100, 4);
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let gave_up = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::Second {
            wait_for(&gave_up);
            return counted_worker(base, snapshot, &mut seat, &tallies);
        }
        // A limit of its own, which ends the search in the last twentieth of its clock reads.
        let reads = Rc::new(Cell::new(0));
        counted_run(
            base,
            snapshot,
            &limited(u64::MAX, &reads),
            LemmaExchange::over(base),
        );
        let control = limited(reads.get() - reads.get() / 20, &Rc::new(Cell::new(0)));
        let (outbox, inbox) = ends_of(&mut seat);
        let exchange = worker_exchange(base, seat.worker, outbox, inbox);
        let ((answer, evidence, stats), tally) = counted_run(base, snapshot, &control, exchange);
        tallies.lock().unwrap()[0] = Some(tally);
        gave_up.store(true, Ordering::Release);
        report(answer, evidence, stats)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let [unknown, answer] = tallied(tallies);
    assert!(unknown.stopped && unknown.conflicts > 0);
    assert_eq!(committed_ledger(&session), answer.ledger);
}

#[test]
fn producer_that_unwinds_after_its_lemmas_were_taken_fails_the_check() {
    let script = ladder(1, 8);
    let mut session = session_of(&script);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let (ended, taken) = (AtomicBool::new(false), AtomicBool::new(false));
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            counted_worker(base, snapshot, &mut seat, &tallies);
            ended.store(true, Ordering::Release);
            wait_for(&taken);
            panic!("the producer's fault");
        }
        wait_for(&ended);
        let reported = counted_worker(base, snapshot, &mut seat, &tallies);
        taken.store(true, Ordering::Release);
        reported
    };
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        session.check_prepared_by(prepared, LEMMA, STACK, work)
    }))
    .expect_err("the check unwinds");
    assert_eq!(
        unwound.downcast_ref::<&str>(),
        Some(&"the producer's fault")
    );
    let [_, consumer] = tallied(tallies);
    assert_eq!(consumer.imports.imported, 8);
    assert_eq!(session.check_status(), None);
    session.rebuild_after_check_panic().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        own_answer(&script)
    );
}

#[test]
fn users_stop_while_two_real_workers_search_ends_both_and_the_session_answers_its_next_check() {
    // A long ladder in a scope of its own, over a query that is satisfiable without it.
    let ladder = ladder(300, 8);
    let (logic, ladder) = ladder.split_at("(set-logic QF_UF)".len());
    let outside = format!("{logic}(declare-const k Bool)(assert k)");
    let mut session = session_of(&format!("{outside}(push 1){ladder}"));
    let token = CancellationToken::new();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    let tallies = Tallies::default();
    let causes = Mutex::new([None, None]);
    // Each worker sends its lemmas to the user's side: the first one says its search has begun.
    let (first_found, first_seen) = sync_channel(1 << 12);
    let (second_found, second_seen) = sync_channel(1 << 12);
    let found = [first_found, second_found];
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        let (_, nothing) = sync_channel(1);
        let outbox = found[place(seat.worker)].clone();
        let exchange = worker_exchange(base, seat.worker, outbox, nothing);
        let ((answer, evidence, stats), tally) =
            counted_run(base, snapshot, seat.control, exchange);
        tallies.lock().unwrap()[place(seat.worker)] = Some(tally);
        causes.lock().unwrap()[place(seat.worker)] = seat.stop_cause();
        report(answer, evidence, stats)
    };
    let user = token.clone();
    let answered = std::thread::scope(|scope| {
        scope.spawn(move || {
            // The user stops the check when each worker's search has found a lemma.
            for seen in [first_seen, second_seen] {
                let begun = seen.recv_timeout(Duration::from_secs(60));
                assert!(begun.is_ok(), "a worker's search found no lemma");
            }
            user.cancel();
        });
        session.check_prepared_by(prepared, LEMMA, STACK, work)
    });
    assert_eq!(answered, Ok(CANCELLED));
    // The stop found each worker in its search, after a lemma of its own and before its answer,
    // and the parent handed it on: a worker's control never reads the user's token.
    for tally in tallied(tallies) {
        assert!(tally.stopped && tally.decisions > 0 && tally.counts.sent > 0);
    }
    assert_eq!(
        causes.into_inner().unwrap(),
        [Some(StopCause::ExternalStop); 2]
    );
    assert!(session.current_model_handle().is_none());
    load_script(&mut session, "(pop 1)");
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        own_answer(&outside)
    );
}

#[test]
fn users_stop_after_a_real_workers_answer_was_selected_is_the_checks_answer() {
    let script = format!("{DECLARATIONS}{UNSAT}");
    let mut session = session_of(&script);
    let token = CancellationToken::new();
    let commits = session.result_commits;
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    let tallies = Tallies::default();
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        let reported = counted_worker(base, snapshot, &mut seat, &tallies);
        if seat.worker == WorkerId::Second {
            // The run stops the loser when it has selected the winner's answer. The user stops
            // the check then, before the run has joined its workers.
            stop_of(&seat);
            token.cancel();
        }
        reported
    };
    assert_eq!(
        session.check_prepared_by(prepared, LEMMA, STACK, work),
        Ok(CANCELLED)
    );
    // The first worker had refuted the query, and its refutation is not the session's result.
    let [selected, _] = tallied(tallies);
    assert!(selected.ledger.is_some());
    assert_eq!(committed_ledger(&session), None);
    assert_eq!(session.result_commits, commits + 1);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        own_answer(&script)
    );
}

#[test]
fn loser_stopped_in_the_middle_of_its_real_search_is_joined_and_the_winners_answer_stands() {
    let script = ladder(200, 4);
    let mut session = session_of(&script);
    let commits = session.result_commits;
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let decided = AtomicBool::new(false);
    // The lemmas of the loser's search, which tell its peer that the search has begun.
    let (found, seen) = sync_channel(1 << 12);
    let seen = Mutex::new(seen);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            let reported = counted_worker(base, snapshot, &mut seat, &tallies);
            decided.store(true, Ordering::Release);
            // The answer is reported when the peer's search has found its first lemma.
            let begun = seen.lock().unwrap().recv_timeout(Duration::from_secs(60));
            assert!(begun.is_ok(), "the peer's search found no lemma");
            return reported;
        }
        // The loser starts its search when its peer has its answer, and the run stops it there.
        wait_for(&decided);
        let exchange = LemmaExchange::exporting(base, found.clone());
        let ((answer, evidence, stats), tally) =
            counted_run(base, snapshot, seat.control, exchange);
        tallies.lock().unwrap()[1] = Some(tally);
        report(answer, evidence, stats)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let [winner, loser] = tallied(tallies);
    // The stop found the loser between its first lemma and its answer.
    assert!(loser.stopped && loser.decisions > 0 && loser.counts.sent > 0);
    assert!(loser.conflicts < winner.conflicts);
    assert_eq!(committed_ledger(&session), winner.ledger);
    assert_eq!(session.result_commits, commits + 1);
}

#[test]
fn lemmas_and_the_answer_of_a_two_worker_check_expire_with_its_query() {
    // The rung is declared and asserted in a scope of its own.
    let rung = ladder(1, 8);
    let (logic, rung) = rung.split_at("(set-logic QF_UF)".len());
    let outside = format!("{logic}(declare-const k Bool)(assert k)");
    let mut session = session_of(&format!("{outside}(push 1){rung}"));
    // The check in the scope: the second worker decides on the lemmas of the first.
    let earlier = lemmas_of(&admitted(&mut session));
    let prepared = admitted(&mut session);
    let (answered, [_, consumer]) = check_with_a_producer(&mut session, prepared, WorkerId::First);
    assert_fresh(&session, answered, &format!("{outside}{rung}"));
    assert_eq!(consumer.imports.imported, 8);
    // The scope ends, and with it the result that rested on those lemmas.
    load_script(&mut session, "(pop 1)");
    assert_eq!(session.check_status(), None);
    // The lemmas of the earlier check reach a real worker of the next check, whose base has
    // none of their atoms: it drops each before its checker and answers as a fresh check of
    // the query that is left.
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let queued = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            for lemma in &earlier {
                seat.outbox.try_send(copy(lemma)).unwrap();
            }
            tallies.lock().unwrap()[0] = Some(alone(base, snapshot, WorkerId::Second).1);
            queued.store(true, Ordering::Release);
            return Report::Unknown(INCOMPLETE);
        }
        wait_for(&queued);
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &outside);
    let [without, with] = tallied(tallies);
    assert_eq!(
        with.imports,
        ImportCounts {
            foreign: earlier.len() as u64,
            ..ImportCounts::default()
        }
    );
    assert_eq!(with.sat, without.sat);
}

#[test]
fn lemmas_of_another_check_over_atoms_this_check_has_are_judged_by_its_own_checker() {
    let script = ladder(1, 8) + "(declare-const g Bool)";
    let mut session = session_of(&script);
    // The lemmas of a check of the same assertions under an assumption.
    let assumed = admitted_by(&mut session, "(check-sat-assuming (g))");
    let earlier = lemmas_of(&assumed);
    drop(assumed);
    assert_eq!(earlier.len(), 8);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let queued = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            // Four of the earlier lemmas, and beside each the same clause without a literal.
            for lemma in &earlier[..4] {
                seat.outbox.try_send(copy(lemma)).unwrap();
                let unguarded = recrafted(lemma, |clause| {
                    clause.pop();
                });
                seat.outbox.try_send(unguarded).unwrap();
            }
            tallies.lock().unwrap()[0] = Some(alone(base, snapshot, WorkerId::Second).1);
            queued.store(true, Ordering::Release);
            return Report::Unknown(INCOMPLETE);
        }
        wait_for(&queued);
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, &script);
    let [_, with] = tallied(tallies);
    // A packet names no check. What this check's own checker accepts as a lemma over this
    // check's own atoms is taken, whatever check found it, and nothing else is.
    assert_eq!(
        with.imports,
        ImportCounts {
            imported: 4,
            refused: 4,
            foreign: 0,
        }
    );
    assert_eq!(committed_ledger(&session), with.ledger);
}

#[cfg(feature = "proofs")]
#[test]
fn check_in_proof_mode_has_one_worker_shares_nothing_and_answers_as_a_fresh_check() {
    let runs = AtomicUsize::new(0);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        runs.fetch_add(1, Ordering::Relaxed);
        checked_worker(base, snapshot, seat)
    };
    let proving = |script: &str| {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        load_script(&mut session, script);
        session
    };
    for assertions in [UNSAT, SAT] {
        let script = format!("{DECLARATIONS}{assertions}");
        let mut session = proving(&script);
        let searches = session.search_calls;
        let prepared = admitted(&mut session);
        let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
        assert_eq!(
            answered,
            proving(&script).check(&[], CheckLimits::default())
        );
        assert_eq!(answered, own_answer(&script));
        // No worker ran, so no exchange existed: the session's own search decided.
        assert_eq!(runs.load(Ordering::Relaxed), 0);
        assert_eq!(session.search_calls, searches + 1);
    }
}

#[test]
fn workers_of_either_member_order_answer_as_the_fresh_check_on_each_others_lemmas() {
    for (script, refuted) in [(SYMMETRIC_UNSAT, true), (SYMMETRIC_SAT, false)] {
        for producer in WorkerId::BOTH {
            let mut session = session_of(script);
            let prepared = admitted(&mut session);
            let (answered, tallies) = check_with_a_producer(&mut session, prepared, producer);
            assert_fresh(&session, answered, script);
            let (produced, consumed) = (&tallies[place(producer)], &tallies[place(peer(producer))]);
            // Each worker restricts the orbit, and the peer's checker accepts every lemma the
            // producer found under its restriction: a lemma rests on no restriction.
            assert!(produced.restrictions > 0 && consumed.restrictions > 0);
            // Whatever member a restriction takes, no worker refutes the query without a lemma.
            assert!(produced.counts.sent > 0 || !refuted);
            assert_eq!(
                consumed.imports,
                ImportCounts {
                    imported: produced.counts.sent,
                    ..ImportCounts::default()
                }
            );
        }
    }
    // The two workers' searches differ exactly where the second has an order of its own: the
    // one lemma of this query names the member the worker's restriction takes.
    let mut session = session_of(SYMMETRIC_UNSAT);
    let prepared = admitted(&mut session);
    let snapshot = Arc::new(prepared.snapshot().unwrap().clone());
    let base = build_worker_base(Arc::clone(&snapshot), prepared.control().unwrap()).unwrap();
    let [first, second] = WorkerId::BOTH.map(|worker| alone(&base, &snapshot, worker).0);
    assert_eq!((first.len(), second.len()), (1, 1));
    assert_eq!(first != second, orders_differ());
    // The first worker searches as a worker that was asked for no order does.
    let (outbox, sent) = sync_channel(1 << 12);
    let unordered = LemmaExchange::exporting(&base, outbox);
    counted_run(&base, &snapshot, &unlimited(), unordered);
    assert_eq!(sent.try_iter().collect::<Vec<_>>(), first);
}

#[test]
fn restriction_of_one_workers_order_is_refused_by_its_real_peer() {
    let mut session = session_of(SYMMETRIC_UNSAT);
    let prepared = admitted(&mut session);
    let tallies = Tallies::default();
    let queued = AtomicBool::new(false);
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, mut seat: Seat<'_, SharedLemma>| {
        if seat.worker == WorkerId::First {
            // The first worker's restriction gives `x` the member its one lemma is about. The
            // packet asserts that equality as if it were a lemma.
            let (lemmas, _) = alone(base, snapshot, WorkerId::First);
            let restriction =
                SharedLemma::new(Box::new([premise(&lemmas[0])]), lemmas[0].witness()).unwrap();
            seat.outbox.try_send(restriction).unwrap();
            tallies.lock().unwrap()[0] = Some(alone(base, snapshot, WorkerId::Second).1);
            queued.store(true, Ordering::Release);
            return Report::Unknown(INCOMPLETE);
        }
        wait_for(&queued);
        counted_worker(base, snapshot, &mut seat, &tallies)
    };
    let answered = session.check_prepared_by(prepared, LEMMA, STACK, work);
    assert_fresh(&session, answered, SYMMETRIC_UNSAT);
    let [without, with] = tallied(tallies);
    assert_eq!(
        with.imports,
        ImportCounts {
            refused: 1,
            ..ImportCounts::default()
        }
    );
    assert_eq!(with.sat, without.sat);
}

fn undecided(_: EngineAnswer<TransientCertificateFailure>) -> Decision {
    panic!("the outcome carries no worker's answer");
}

#[test]
fn failed_validation_of_a_run_ends_the_check_with_the_decision_it_carries() {
    let rejected = || Ok(FinalDecision::CertificateRejected);
    let outcome = Outcome::Vetoed {
        failure: Failure::Validation {
            worker: WorkerId::First,
            cause: Veto::Decision(rejected()),
        },
        panic: None,
    };
    assert!(matches!(
        Session::decision_of(outcome, undecided),
        Ok(FinalDecision::CertificateRejected)
    ));
}

#[test]
fn unwound_worker_without_a_payload_unwinds_the_check_under_its_name() {
    let outcome = Outcome::Vetoed {
        failure: Failure::Unwound(WorkerId::Second),
        panic: None,
    };
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        Session::decision_of(outcome, undecided)
    }))
    .map(|_| ())
    .expect_err("the check unwinds");
    assert_eq!(
        unwound.downcast_ref::<String>().map(String::as_str),
        Some("Second of the check unwound")
    );
}

#[test]
#[should_panic(expected = "the scoped run gives its arbiter no impossible event: NoValidation")]
fn event_the_runs_arbiter_refused_is_a_fault_of_the_run() {
    let outcome = Outcome::Vetoed {
        failure: Failure::Refused(Refusal::NoValidation),
        panic: None,
    };
    let _ = Session::decision_of(outcome, undecided);
}

/// How a check of the mixed run ends.
#[derive(Clone, Copy)]
enum Ending {
    Unsat,
    Sat,
    Stop,
    CertificateFailure,
    RejectedArtifact,
    Unwinding,
}

/// Every ending in turn. An answer follows each failed check: two failed checks in a row leave a
/// session unusable, whoever ran them.
const ENDINGS: [Ending; 8] = [
    Ending::Unsat,
    Ending::Stop,
    Ending::Sat,
    Ending::CertificateFailure,
    Ending::Unsat,
    Ending::RejectedArtifact,
    Ending::Sat,
    Ending::Unwinding,
];

const MIXED_DECLARATIONS: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)\
    (declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun h (Bool) U)\
    (declare-const p Bool)";
const MIXED_FAULTED: &str = "(assert (distinct (h true) (h false) (h p)))";

/// What a kept snapshot, base or result would hold on to: the session's arena, by its strong
/// count when a check is admitted, and the term table of the check's own snapshot.
type Held = (usize, Weak<TermTable>);

/// One two-worker check of the session in a scope of its own, ended as `ending` says.
fn mixed_check(
    session: &mut Session,
    ending: Ending,
    arenas: &mut Vec<Weak<RwLock<IrArena>>>,
) -> Held {
    let assertions = match ending {
        Ending::Sat => SAT,
        Ending::CertificateFailure => MIXED_FAULTED,
        _ => UNSAT,
    };
    load_script(session, &format!("(push 1){assertions}"));
    let token = CancellationToken::new();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    if arenas
        .last()
        .is_none_or(|last| !last.ptr_eq(&Arc::downgrade(&session.ir)))
    {
        arenas.push(Arc::downgrade(&session.ir));
    }
    let held = (
        Arc::strong_count(&session.ir),
        Arc::downgrade(prepared.snapshot().unwrap().term_table()),
    );
    let work = |base: &WorkerBase, snapshot: &QuerySnapshot, seat: Seat<'_, SharedLemma>| {
        let second = seat.worker == WorkerId::Second;
        match ending {
            Ending::Stop => {
                token.cancel();
                stop_of(&seat);
            }
            Ending::CertificateFailure if second => {
                let mut stats = EngineStats::default();
                let failed = crate::engine::encode::solve_with_transient_fault(
                    snapshot,
                    &unlimited(),
                    &mut stats,
                    TransientSite::RequestConflict,
                );
                return report(failed, None, stats);
            }
            Ending::RejectedArtifact if second => {
                let rejected = EngineAnswer::Rejected(ArtifactError::EmptyProvenance);
                return report(rejected, None, EngineStats::default());
            }
            Ending::Unwinding if second => panic!("a worker's fault"),
            _ => {}
        }
        checked_worker(base, snapshot, seat)
    };
    let answered = catch_unwind(AssertUnwindSafe(|| {
        session.check_prepared_by(prepared, LEMMA, STACK, work)
    }));
    match (ending, answered) {
        (Ending::Unsat, Ok(Ok(CheckStatus::Unsat))) | (Ending::Sat, Ok(Ok(CheckStatus::Sat))) => {}
        (Ending::Stop, Ok(Ok(CANCELLED))) => {}
        (
            Ending::CertificateFailure,
            Ok(Ok(CheckStatus::Unknown(UnknownReason::CertificateRejected))),
        ) => {}
        (Ending::RejectedArtifact, Ok(Err(CheckError::Internal(CheckPhase::EncodingCheck)))) => {}
        (Ending::Unwinding, Err(_)) => session.rebuild_after_check_panic().unwrap(),
        (_, answered) => panic!("the check ended as {answered:?}"),
    }
    load_script(session, "(pop 1)");
    held
}

/// Runs `checks` two-worker checks on one session, every ending in turn, and returns what each
/// admission found held with every arena the session had.
fn mixed_checks(checks: usize) -> (Session, Vec<Held>, Vec<Weak<RwLock<IrArena>>>) {
    let mut session = session_of(MIXED_DECLARATIONS);
    let mut arenas = Vec::new();
    let held = (0..checks)
        .map(|check| mixed_check(&mut session, ENDINGS[check % ENDINGS.len()], &mut arenas))
        .collect();
    (session, held, arenas)
}

#[test]
fn two_hundred_checks_of_every_ending_leave_no_query_storage_held() {
    let (session, held, arenas) = mixed_checks(200);
    // Each admission finds held what the admission one round of endings before it found.
    let rounds = ENDINGS.len();
    for check in 2 * rounds..held.len() {
        assert_eq!(held[check].0, held[check - rounds].0, "check {check}");
    }
    // Nothing holds the snapshot of a check that is not the session's last.
    let (_, earlier) = held.split_last().unwrap();
    for (check, (_, terms)) in earlier.iter().enumerate() {
        assert_eq!(terms.strong_count(), 0, "check {check}");
    }
    // Every arena the session replaced after a failed check is gone.
    let current = Arc::downgrade(&session.ir);
    let replaced: Vec<_> = arenas
        .iter()
        .filter(|arena| !arena.ptr_eq(&current))
        .collect();
    assert!(replaced.len() >= 200 / rounds);
    for arena in replaced {
        assert_eq!(arena.strong_count(), 0);
    }
}

/// The resident memory of the process, in kibibytes.
fn resident_kib() -> u64 {
    let statm = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: u64 = statm.split_whitespace().nth(1).unwrap().parse().unwrap();
    pages * 4
}

#[test]
#[ignore = "resident memory audit; run alone in its process"]
fn resident_memory_of_a_session_after_many_two_worker_checks() {
    let mut session = session_of(MIXED_DECLARATIONS);
    let mut arenas = Vec::new();
    let mut row = String::from("RESIDENT_ROW");
    // The audit keeps one handle, of the check before, and no handle of an arena.
    let mut before: Option<Held> = None;
    let mut kept = 0;
    for check in 1..=2_000 {
        let ending = ENDINGS[(check - 1) % ENDINGS.len()];
        let (arena, terms) = mixed_check(&mut session, ending, &mut arenas);
        arenas.clear();
        if let Some((_, earlier)) = before.replace((arena, terms)) {
            kept += usize::from(earlier.strong_count() > 0);
        }
        if [20, 200, 1_000, 2_000].contains(&check) {
            let resident = resident_kib();
            row += &format!("\tafter {check} checks: {resident} KiB, arena held by {arena}");
        }
    }
    println!("{row}\tsnapshots of earlier checks held: {kept}");
}
