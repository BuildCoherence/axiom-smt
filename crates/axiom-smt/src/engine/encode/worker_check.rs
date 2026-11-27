//! The checked engine run of a worker over a frozen worker base.

use std::time::Instant;

use crate::certify::{
    AcceptedStepId, AtomRef, CertificateRule, CheckBinding, Clause, Literal, SatLiteral,
    TransientCertificateFailure, TransientCertificateSink, TransientEvidence, TransientPayload,
    TransientSite, UnsatEvidenceLevel,
};
use crate::check_control::CheckControl;
use crate::query::{ProofMode, QuerySnapshot};

use super::super::ir::AtomId;
use super::super::lit::{Lit, Var};
use super::super::retained::ReplayIncompatibility;
use super::super::sat::certificate::{NoLrat, ProofPolicy};
use super::super::sat::{SolveResult, Solver};
use super::super::symmetry::MemberOrder;
use super::super::theory::{TheoryHub, UfOnly};
use super::super::worker::base::{BaseError, WorkerBase};
use super::super::worker::exchange::{LemmaExchange, SharedLemma};
use super::structural_capture::{
    CapturePolicy, CaptureStorage, IntroductionRecipe, SubmissionDisposition,
};
use super::{solve_with_dag, CheckingCertificate, EngineAnswer, EngineStats};

/// Selects the lemma exchange as the capture storage of a checked worker's sink.
struct LemmaSharing;

impl CapturePolicy for LemmaSharing {
    const RETAIN: bool = false;
    type Source<'a> = ();
    type Storage = LemmaExchange;
    fn source(_: &QuerySnapshot) -> Self::Source<'_> {}
    fn prepare(
        _: &LemmaExchange,
        _: &(),
        _: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
        Ok(None)
    }
}

// The exchange keeps no replay capture: it takes the atom registrations and the theory lemmas,
// and its owner's search takes the peer's lemmas.
impl CaptureStorage for LemmaExchange {
    const SHARES_LEMMAS: bool = true;
    fn record(
        &mut self,
        _: &CertificateRule,
        _: AcceptedStepId,
        _: IntroductionRecipe,
        _: &CheckBinding,
        _: SubmissionDisposition,
    ) {
    }
    fn reject(&mut self, _: ReplayIncompatibility) {}
    fn failure(&self) -> Option<ReplayIncompatibility> {
        None
    }
    fn introductions(&self) -> &[IntroductionRecipe] {
        &[]
    }
    fn registered_atom(&mut self, atom: AtomId, literal: Lit) {
        self.register_atom(atom, literal);
    }
    fn offer_theory_lemma(&mut self, clause: &[SatLiteral], rule: &CertificateRule) {
        self.offer(clause, rule);
    }
    fn accept_theory_lemma(&mut self) {
        self.accept();
    }
    fn member_order(&self) -> MemberOrder {
        LemmaExchange::member_order(self)
    }
    fn search<P: ProofPolicy, R: CapturePolicy<Storage = Self>>(
        solver: &mut WorkerSolver<'_, P, R>,
        assumptions: &[Lit],
        stop: &mut dyn FnMut() -> bool,
    ) -> SolveResult {
        search_taking_lemmas(solver, assumptions, stop)
    }
}

type WorkerSolver<'a, P, R> = Solver<TheoryHub<UfOnly>, CheckingCertificate<'a, P, R>>;

/// Searches in slices, draining bounded inbox batches before each slice and keeping learned clauses.
/// Each take polls the worker's control; full batches ask `stop` before another batch.
/// The inbox closes at search end. A worker that decides true first sets that phase before its
/// first slice.
fn search_taking_lemmas<P: ProofPolicy, R: CapturePolicy<Storage = LemmaExchange>>(
    solver: &mut WorkerSolver<'_, P, R>,
    assumptions: &[Lit],
    stop: &mut dyn FnMut() -> bool,
) -> SolveResult {
    const { assert!(!P::ENABLED, "a sink that records proofs takes no lemmas") };
    if solver.certificate.structural_capture.decides_true_first() {
        for variable in 0..solver.num_vars() {
            solver.set_phase(Var(variable), true);
        }
    }
    let Some(inbox) = solver.certificate.structural_capture.take_inbox() else {
        return solver.solve(assumptions, stop);
    };
    let control = solver.certificate.control;
    let mut arrived = None;
    loop {
        #[cfg(test)]
        super::super::worker::scoped::before_lemma_drain();
        let mut taken = 0;
        let mut stopped = drain_lemmas(
            &inbox,
            &mut arrived,
            &mut || control.is_some_and(|control| control.poll().is_err()),
            |lemma| {
                import(solver, lemma);
                taken += 1;
            },
        );
        if !stopped && taken == super::super::worker::scoped::LEMMA_QUEUE {
            #[cfg(test)]
            super::super::worker::scoped::before_lemma_drain();
            stopped = stop();
            if !stopped {
                continue;
            }
        }
        // A true poll ends the slice, so a lemma taken here is imported before the next slice.
        let result = solver.solve(assumptions, &mut || {
            #[cfg(test)]
            super::super::worker::scoped::before_lemma_drain();
            stop() || stopped || {
                arrived = inbox.try_recv().ok();
                arrived.is_some()
            }
        });
        if stopped || arrived.is_none() {
            return result;
        }
    }
}

/// Takes one bounded batch, asking the search's stop before each lemma.
pub(crate) fn drain_lemmas(
    inbox: &std::sync::mpsc::Receiver<SharedLemma>,
    arrived: &mut Option<SharedLemma>,
    stop: &mut dyn FnMut() -> bool,
    mut take: impl FnMut(SharedLemma),
) -> bool {
    for _ in 0..super::super::worker::scoped::LEMMA_QUEUE {
        if stop() {
            return true;
        }
        let Some(lemma) = arrived.take().or_else(|| inbox.try_recv().ok()) else {
            break;
        };
        take(lemma);
    }
    false
}

/// Takes one lemma of the peer over the worker's own literals. The worker's checker judges the
/// lemma before anything is submitted, because a rejected submission would end the worker's own
/// stream. An accepted lemma is submitted as the worker's own theory lemma, and its clause is
/// admitted as valid for this check alone.
fn import<P: ProofPolicy, R: CapturePolicy<Storage = LemmaExchange>>(
    solver: &mut WorkerSolver<'_, P, R>,
    lemma: SharedLemma,
) {
    let (clause, witness) = lemma.into_parts();
    let sink = &mut solver.certificate;
    let Some(literals) = sink.structural_capture.own_clause(&clause) else {
        return;
    };
    let checked: Option<Clause> = literals
        .iter()
        .map(|&literal| checked_literal(sink, literal.into()))
        .collect();
    let accepted = checked.is_some_and(|checked| {
        sink.checker
            .preflight_theory_lemma(&checked, &witness)
            .is_ok()
    });
    let imported = accepted && {
        sink.structural_capture.begin_import();
        let submitted = sink.check_transient(TransientEvidence {
            site: TransientSite::CallbackLemma,
            clause: literals.iter().map(|&literal| literal.into()).collect(),
            payload: TransientPayload::Theory(Some(witness)),
        });
        let artifact = solver.assumption_artifact();
        submitted.is_ok() && solver.add_clause_with_artifact(&literals, artifact).is_ok()
    };
    solver.certificate.structural_capture.end_import(imported);
}

/// The literal the sink's transient check submits for `literal`: the term bound to its variable.
fn checked_literal<P: ProofPolicy, R: CapturePolicy>(
    sink: &CheckingCertificate<'_, P, R>,
    literal: SatLiteral,
) -> Option<Literal> {
    let &(term, positive) = sink.sat_terms.get(literal.variable as usize)?.as_ref()?;
    Some(Literal {
        atom: AtomRef::Term(term),
        positive: literal.positive == positive,
    })
}

type SharingCertificate<'a> = CheckingCertificate<'a, NoLrat, LemmaSharing>;

/// The Lemma-checking sink of a worker's run, holding the worker's side of the exchange.
fn sharing_certificate<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    exchange: &mut LemmaExchange,
) -> SharingCertificate<'a> {
    let mut certificate = SharingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(control);
    certificate.structural_capture = std::mem::take(exchange);
    certificate
}

/// Decides the base's query with Lemma checking on the base's frozen DAG and returns its accepted
/// terminal evidence, as [`super::solve_checked`] does from the snapshot. Each theory lemma the
/// checker accepts is offered to `exchange`, whose inbox the search takes the peer's lemmas from.
/// The exchange is the caller's again when the run returns.
pub(crate) fn solve_checked_from_base(
    base: &WorkerBase,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    exchange: &mut LemmaExchange,
) -> Result<
    (
        EngineAnswer<TransientCertificateFailure>,
        Option<UnsatEvidenceLevel>,
    ),
    BaseError,
> {
    base.validate_for(snapshot)?;
    if let Err(reason) = control.poll() {
        return Ok((EngineAnswer::Stopped(reason), None));
    }
    let certificate = sharing_certificate(snapshot, control, exchange);
    stats.dag_nodes = base.dag().len() as u64;
    let mut mark = Instant::now();
    let (answer, mut certificate) =
        solve_with_dag(snapshot, control, stats, certificate, base.dag(), &mut mark);
    *exchange = std::mem::take(&mut certificate.structural_capture);
    Ok(certificate.finish_answer(answer))
}

/// The checked workers of a check that asks for `requested` evidence. A worker takes its peer's
/// lemmas only into a stream that records no proof, so a check in proof mode, or one that asks for
/// Full evidence, keeps one worker.
pub(crate) fn worker_count(snapshot: &QuerySnapshot, requested: UnsatEvidenceLevel) -> usize {
    let proofs = snapshot.config().proof_mode == ProofMode::Enabled;
    if proofs || requested == UnsatEvidenceLevel::Full {
        1
    } else {
        2
    }
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc::{sync_channel, Receiver, TrySendError};
    use std::sync::Arc;
    use std::time::Duration;

    use super::super::super::artifact::{ArtifactError, ArtifactId, ValidityContext};
    use super::super::super::lit::Var;
    use super::super::super::sat::SolveUnknown;
    use super::super::super::worker::exchange::{
        ExchangeCounts, ImportCounts, SharedLemma, SharedLiteral,
    };
    use super::super::tests::prepared_script;
    use super::super::{
        build_worker_base, solve_checked, CertificateEmission, Encoder, HistoryRecording,
    };
    use super::*;
    use crate::certify::{CertificateError, TheoryPayload};
    use crate::check_control::{ResourceKind, StopReason};
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::query::{CancellationToken, CheckLimits};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    const DECLARATIONS: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const c U)(declare-fun f (U) U)(declare-fun h (Bool) Bool)\
        (declare-const p Bool)(declare-const q Bool)(declare-const r Bool)";

    const SEARCHED_UNSAT: &str = "(assert (or (= a b) (= a c)))\
        (assert (not (= (f a) (f b))))(assert (not (= (f a) (f c))))(check-sat)";

    type CheckedAnswer = (
        EngineAnswer<TransientCertificateFailure>,
        Option<UnsatEvidenceLevel>,
    );

    fn prepared(script: &str) -> (Arc<QuerySnapshot>, CheckControl) {
        let (_, snapshot, control) = prepared_script(&format!("{DECLARATIONS}{script}"));
        (Arc::new(snapshot), control)
    }

    /// The reconstructed values of a SAT answer, or `None` for an UNSAT answer with a valid ledger.
    fn decided(snapshot: &QuerySnapshot, answer: CheckedAnswer) -> Option<Vec<u32>> {
        match answer {
            (EngineAnswer::Sat(mut candidate), None) => {
                candidate.reconstruct(snapshot).unwrap();
                Some(candidate.into_parts().0)
            }
            (EngineAnswer::Unsat(artifacts), Some(UnsatEvidenceLevel::Lemma)) => {
                artifacts.validate_for(snapshot).unwrap();
                None
            }
            _ => panic!("expected a decided answer with its evidence"),
        }
    }

    fn assert_same_run(worker: &EngineStats, fresh: &EngineStats) {
        assert_eq!(worker.dag_nodes, fresh.dag_nodes);
        assert_eq!(worker.vars, fresh.vars);
        assert_eq!(worker.clauses, fresh.clauses);
        assert_eq!(worker.symmetry_clauses, fresh.symmetry_clauses);
        assert_eq!(worker.learned_equalities, fresh.learned_equalities);
        assert_eq!(worker.sat.decisions, fresh.sat.decisions);
        assert_eq!(worker.sat.conflicts, fresh.sat.conflicts);
        assert_eq!(worker.sat.theory_conflicts, fresh.sat.theory_conflicts);
    }

    #[test]
    fn two_checked_workers_from_one_base_answer_as_a_fresh_checked_solve() {
        let mut statuses = Vec::new();
        let mut theory_conflicts = 0;
        for script in [
            "(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)",
            SEARCHED_UNSAT,
            "(assert (distinct (f a) (f b) (f c)))(assert (or (= a b) (= b c)))(check-sat)",
            "(assert (or p q))(check-sat-assuming ((not p) q q))",
            "(assert (xor p q))(check-sat-assuming (p q))",
            "(assert (= (ite p a b) a))(assert (not (= a b)))(check-sat-assuming (p))",
            "(assert (h (xor p q r)))(assert (h (not p)))(check-sat-assuming (q))",
            "(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))(check-sat)",
            "(check-sat)",
        ] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let mut fresh_stats = EngineStats::default();
            let fresh = decided(
                &snapshot,
                solve_checked(&snapshot, &control, &mut fresh_stats),
            );
            for _ in 0..2 {
                let mut stats = EngineStats::default();
                let answer = solve_checked_from_base(
                    &base,
                    &snapshot,
                    &control,
                    &mut stats,
                    &mut LemmaExchange::default(),
                )
                .unwrap();
                assert_eq!(decided(&snapshot, answer), fresh, "{script}");
                assert_same_run(&stats, &fresh_stats);
                theory_conflicts += stats.sat.theory_conflicts;
            }
            statuses.push(fresh.is_some());
        }
        assert!(statuses.contains(&true) && statuses.contains(&false));
        assert!(theory_conflicts > 0);
    }

    #[test]
    fn two_checked_workers_run_concurrently_on_one_borrowed_base() {
        for script in [
            SEARCHED_UNSAT,
            "(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))(check-sat)",
        ] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let fresh = decided(
                &snapshot,
                solve_checked(&snapshot, &control, &mut EngineStats::default()),
            );
            let (base, snapshot) = (&*base, &*snapshot);
            let answers = std::thread::scope(|scope| {
                let workers = [(); 2].map(|()| {
                    scope.spawn(move || {
                        let control = CheckControl::new(&CheckLimits::default());
                        let mut stats = EngineStats::default();
                        let mut exchange = LemmaExchange::default();
                        solve_checked_from_base(base, snapshot, &control, &mut stats, &mut exchange)
                            .unwrap()
                    })
                });
                workers.map(|worker| worker.join().unwrap())
            });
            for answer in answers {
                assert_eq!(decided(snapshot, answer), fresh, "{script}");
            }
        }
    }

    #[test]
    fn base_frozen_for_another_capture_is_refused_before_the_run() {
        let (snapshot, control) = prepared(SEARCHED_UNSAT);
        let base = build_worker_base(snapshot, &control).unwrap();
        let (other, other_control) = prepared(SEARCHED_UNSAT);
        let mut stats = EngineStats::default();
        let mut exchange = LemmaExchange::default();
        assert!(matches!(
            solve_checked_from_base(&base, &other, &other_control, &mut stats, &mut exchange),
            Err(BaseError::IncompatibleCapture)
        ));
        assert_eq!(stats.dag_nodes, 0);
    }

    #[test]
    fn stop_before_the_run_leaves_the_pass_sizes_zero() {
        let (snapshot, control) = prepared(SEARCHED_UNSAT);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let token = CancellationToken::new();
        let cancelled = CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        });
        token.cancel();
        let mut stats = EngineStats::default();
        let mut exchange = LemmaExchange::default();
        assert!(matches!(
            solve_checked_from_base(&base, &snapshot, &cancelled, &mut stats, &mut exchange),
            Ok((EngineAnswer::Stopped(StopReason::Cancelled), None))
        ));
        assert_eq!(stats.dag_nodes, 0);
    }

    #[test]
    fn checker_stop_during_the_run_keeps_its_resource_reason() {
        let (snapshot, control) = prepared(SEARCHED_UNSAT);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        super::super::CERTIFICATE_FAULT.set(Some("stop-transient"));
        let mut stats = EngineStats::default();
        let mut exchange = LemmaExchange::default();
        assert!(matches!(
            solve_checked_from_base(&base, &snapshot, &control, &mut stats, &mut exchange),
            Ok((
                EngineAnswer::Stopped(StopReason::ResourceExhausted(ResourceKind::Steps)),
                None
            ))
        ));
        assert!(stats.vars > 0);
    }

    /// One exporting worker run with the lemmas its outbox took, its counts, and the run's own
    /// record of every theory lemma it submitted: the raw clause and the witness.
    struct ExportingRun {
        lemmas: Vec<SharedLemma>,
        counts: ExchangeCounts,
        submitted: Vec<(Vec<SatLiteral>, TheoryPayload)>,
        stats: EngineStats,
    }

    fn exporting_run(
        base: &WorkerBase,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        capacity: usize,
    ) -> ExportingRun {
        let _recording = super::super::enable_history_recording();
        let (outbox, inbox) = sync_channel(capacity);
        let mut exchange = LemmaExchange::exporting(base, outbox);
        let certificate = sharing_certificate(snapshot, control, &mut exchange);
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_dag(
            snapshot,
            control,
            &mut stats,
            certificate,
            base.dag(),
            &mut Instant::now(),
        );
        assert!(matches!(
            answer,
            EngineAnswer::Sat(_) | EngineAnswer::Unsat(_)
        ));
        let clauses = certificate
            .transient_raw()
            .iter()
            .filter(|(_, _, theory)| *theory)
            .map(|(_, clause, _)| clause.clone());
        let witnesses = certificate
            .transient_theory_payloads()
            .iter()
            .map(|(_, witness)| witness.clone());
        ExportingRun {
            submitted: clauses.zip(witnesses).collect(),
            counts: certificate.structural_capture.counts(),
            lemmas: inbox.try_iter().collect(),
            stats,
        }
    }

    fn literal_set(clause: &[SatLiteral]) -> Vec<(u32, bool)> {
        let mut set: Vec<_> = clause
            .iter()
            .map(|literal| (literal.variable, literal.positive))
            .collect();
        set.sort_unstable();
        set.dedup();
        set
    }

    #[test]
    fn worker_exports_each_accepted_lemma_once_over_the_atoms_of_its_literals() {
        let (mut sent, mut repeated) = (0, 0);
        for script in [
            SEARCHED_UNSAT,
            "(assert (distinct (f a) (f b) (f c)))(assert (or (= a b) (= b c)))(check-sat)",
            "(assert (or (= a b) (= b c)))(assert (= (f a) (f c)))(check-sat)",
            "(assert (or (= a b) (= a c)))(assert (or (not (= (f a) (f b))) q))\
             (assert (or (not (= (f a) (f c))) q))(assert (or (not q) (= b c)))\
             (assert (or (not q) (not (= (f b) (f c)))))(check-sat)",
            SEARCHED_DEEP,
            "(declare-const d U)(declare-const e U)(declare-fun g (U U) U)\
             (assert (or (= a b) (= c d)))(assert (or (= b c) (= d e)))(assert (or (= a c) (= b e) p))\
             (assert (or (not (= (g a c) (g b d))) (not (= (g b d) (g c e))) q))\
             (assert (or (not q) (not (= (f a) (f e))) (not p)))(assert (or (= a e) (not q)))\
             (assert (not (= (f (g a b)) (f (g b a)))))(assert (or (= a b) (= b e)))(check-sat)",
        ] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let run = exporting_run(&base, &snapshot, &control, 1 << 10);
            let mut expected = Vec::new();
            let mut last = Vec::new();
            for (clause, witness) in &run.submitted {
                let set = literal_set(clause);
                if set != last {
                    expected.push((clause, witness));
                }
                last = set;
            }
            assert_eq!(
                run.counts,
                ExchangeCounts {
                    sent: expected.len() as u64,
                    full: 0,
                    withheld: 0,
                    repeated: (run.submitted.len() - expected.len()) as u64,
                },
                "{script}"
            );
            assert_eq!(run.lemmas.len(), expected.len(), "{script}");
            for (lemma, (clause, witness)) in run.lemmas.iter().zip(expected) {
                assert_eq!(lemma.witness(), witness, "{script}");
                assert_eq!(lemma.clause().len(), clause.len(), "{script}");
                for (shared, raw) in lemma.clause().iter().zip(clause) {
                    let bound = base.atom_literal(&snapshot, shared.atom).unwrap();
                    assert_eq!(bound.variable.index(), raw.variable as usize, "{script}");
                    assert_eq!(shared.negated, raw.positive == bound.negative, "{script}");
                }
            }
            sent += run.counts.sent;
            repeated += run.counts.repeated;
        }
        assert!(sent > 0 && repeated > 0);
    }

    const SEARCHED_DEEP: &str = "(declare-const d U)(declare-const e U)(declare-fun g (U U) U)\
        (assert (or (= a b) (= a c) (= a d)))(assert (or (= b e) (= c e) (= d e)))\
        (assert (or (= d b) (= d c) p))(assert (or (not p) (= e c) (= e b)))\
        (assert (not (= (g a e) (g e a))))(assert (not (= (g b c) (g c b))))\
        (assert (not (= (g d a) (g a d))))(assert (not (= (f a) (f e))))(check-sat)";

    #[test]
    fn exporting_worker_answers_as_a_fresh_solve_and_hands_its_exchange_back() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let mut fresh_stats = EngineStats::default();
        let fresh = decided(
            &snapshot,
            solve_checked(&snapshot, &control, &mut fresh_stats),
        );
        let direct = exporting_run(&base, &snapshot, &control, 1 << 10);
        assert!(direct.counts.sent > 1);
        let (outbox, inbox) = sync_channel(1 << 10);
        let mut exchange = LemmaExchange::exporting(&base, outbox);
        let mut stats = EngineStats::default();
        let answer =
            solve_checked_from_base(&base, &snapshot, &control, &mut stats, &mut exchange).unwrap();
        assert_eq!(decided(&snapshot, answer), fresh);
        assert_same_run(&stats, &fresh_stats);
        assert_eq!(exchange.counts(), direct.counts);
        assert_eq!(inbox.try_iter().collect::<Vec<_>>(), direct.lemmas);
    }

    #[test]
    fn full_outbox_drops_lemmas_and_leaves_the_run_unchanged() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let roomy = exporting_run(&base, &snapshot, &control, 1 << 10);
        let tight = exporting_run(&base, &snapshot, &control, 1);
        assert_eq!(
            tight.counts,
            ExchangeCounts {
                sent: 1,
                full: roomy.counts.sent - 1,
                ..roomy.counts
            }
        );
        assert_eq!(tight.lemmas, roomy.lemmas[..1]);
        assert_same_run(&tight.stats, &roomy.stats);
    }

    #[test]
    fn lemma_its_checker_rejects_is_not_exported() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (outbox, inbox) = sync_channel(1 << 10);
        let mut exchange = LemmaExchange::exporting(&base, outbox);
        super::super::CERTIFICATE_FAULT.set(Some("euf"));
        let mut stats = EngineStats::default();
        assert!(matches!(
            solve_checked_from_base(&base, &snapshot, &control, &mut stats, &mut exchange),
            Ok((EngineAnswer::CertificateFailure(_), None))
        ));
        assert_eq!(exchange.counts(), ExchangeCounts::default());
        assert_eq!(inbox.try_iter().count(), 0);
    }

    /// The lemmas a worker of the base sends over its whole run.
    fn sent_lemmas(
        base: &WorkerBase,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Vec<SharedLemma> {
        let (outbox, inbox) = sync_channel(1 << 10);
        let mut exchange = LemmaExchange::exporting(base, outbox);
        let mut stats = EngineStats::default();
        solve_checked_from_base(base, snapshot, control, &mut stats, &mut exchange).unwrap();
        inbox.try_iter().collect()
    }

    fn copy(lemma: &SharedLemma) -> SharedLemma {
        SharedLemma::new(lemma.clause().into(), lemma.witness()).unwrap()
    }

    /// The lemma with its clause rewritten and its witness kept.
    fn recrafted(lemma: &SharedLemma, craft: impl FnOnce(&mut [SharedLiteral])) -> SharedLemma {
        let mut clause = lemma.clause().to_vec();
        craft(&mut clause);
        SharedLemma::new(clause.into(), lemma.witness()).unwrap()
    }

    /// The lemma as a sender writes it whose numbering read each literal's variable as the atom of
    /// the next literal: every atom is one the receiver registered, on the wrong literal.
    fn permuted(lemma: &SharedLemma) -> SharedLemma {
        recrafted(lemma, |clause| {
            let first = clause[0].atom;
            for index in 1..clause.len() {
                clause[index - 1].atom = clause[index].atom;
            }
            clause[clause.len() - 1].atom = first;
        })
    }

    /// The lemma as a sender writes it whose numbering read every variable as one atom.
    fn colliding(lemma: &SharedLemma) -> SharedLemma {
        recrafted(lemma, |clause| {
            let atom = clause[0].atom;
            for literal in clause {
                literal.atom = atom;
            }
        })
    }

    /// The lemma with the last step of its witness dropped.
    fn shortened(lemma: &SharedLemma) -> SharedLemma {
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = lemma.witness();
        let witness = TheoryPayload::QfUfOrderedConflict {
            literals: literals.clone(),
            steps: steps[..steps.len() - 1].into(),
        };
        SharedLemma::new(lemma.clause().into(), &witness).unwrap()
    }

    /// An atom of a base frozen for another capture of the script.
    fn alien_atom(script: &str) -> AtomId {
        let (snapshot, control) = prepared(script);
        build_worker_base(snapshot, &control).unwrap().atoms()[0].atom
    }

    /// An inbox that holds `packets` before the run starts.
    fn preloaded(packets: Vec<SharedLemma>) -> Receiver<SharedLemma> {
        let (outbox, inbox) = sync_channel(packets.len().max(1));
        for packet in packets {
            outbox.try_send(packet).unwrap();
        }
        inbox
    }

    /// The worker's own literal of a packet literal, read from the base: these queries number a
    /// worker's variables as their base does.
    fn own_literal(base: &WorkerBase, snapshot: &QuerySnapshot, literal: &SharedLiteral) -> Lit {
        let bound = base.atom_literal(snapshot, literal.atom).unwrap();
        Var(bound.variable.index() as u32).lit(bound.negative != literal.negated)
    }

    /// The snapshot of a further check of the session.
    fn next_check(session: &mut Session) -> QuerySnapshot {
        let mut reader = SExprReader::new("worker.smt2");
        reader.feed(b"(check-sat)").unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("the reader holds the check command");
        };
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
            panic!("the command prepares a check");
        };
        prepared.into_ready().unwrap().0
    }

    /// One worker run read from its sink: the answer, both sides' counts, every transient check
    /// the sink was handed, and the number of witness checks its checker ran.
    struct RecordedRun {
        answer: CheckedAnswer,
        counts: ExchangeCounts,
        imports: ImportCounts,
        stats: EngineStats,
        transient: Vec<(TransientSite, Vec<SatLiteral>, bool)>,
        witness_checks: usize,
    }

    fn recorded_run(
        base: &WorkerBase,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        mut exchange: LemmaExchange,
    ) -> RecordedRun {
        let _recording = super::super::enable_history_recording();
        let certificate = sharing_certificate(snapshot, control, &mut exchange);
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_dag(
            snapshot,
            control,
            &mut stats,
            certificate,
            base.dag(),
            &mut Instant::now(),
        );
        RecordedRun {
            counts: certificate.structural_capture.counts(),
            imports: certificate.structural_capture.imports(),
            transient: certificate.transient_raw().to_vec(),
            witness_checks: certificate.checker.ordered_checks,
            answer: certificate.finish_answer(answer),
            stats,
        }
    }

    /// A worker's solver as its search receives it, with that search's assumptions.
    struct Staged<'a> {
        encoder: Encoder<'a, SharingCertificate<'a>>,
        assumptions: Vec<Lit>,
        _recording: HistoryRecording,
    }

    fn staged<'a>(
        base: &'a WorkerBase,
        snapshot: &'a QuerySnapshot,
        control: &'a CheckControl,
        mut exchange: LemmaExchange,
    ) -> Staged<'a> {
        let recording = super::super::enable_history_recording();
        let certificate = sharing_certificate(snapshot, control, &mut exchange);
        let Ok(mut encoder) = Encoder::new_with_certificate(snapshot, base.dag(), certificate)
        else {
            panic!("the base's DAG has an encoder");
        };
        assert!(encoder.encode(control).is_ok());
        encoder.assert_symmetry_breaking();
        assert!(encoder.assert_implied_equalities().is_ok());
        encoder.bind_certificate_nodes();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        Staged {
            encoder,
            assumptions,
            _recording: recording,
        }
    }

    impl Staged<'_> {
        fn import(&mut self, lemma: SharedLemma) {
            import(&mut self.encoder.solver, lemma);
        }

        fn search(&mut self, stop: &mut dyn FnMut() -> bool) -> SolveResult {
            search_taking_lemmas(&mut self.encoder.solver, &self.assumptions, stop)
        }

        fn imports(&self) -> ImportCounts {
            self.encoder.solver.certificate.structural_capture.imports()
        }

        fn witness_checks(&self) -> usize {
            self.encoder.solver.certificate.checker.ordered_checks
        }

        fn submitted(&self) -> &[(TransientSite, Vec<SatLiteral>, bool)] {
            self.encoder.solver.certificate.transient_raw()
        }

        /// What a dropped lemma leaves as it was: the SAT core's counters, variables and root
        /// assignments, and the number of transient checks its sink was handed.
        fn marks(&self) -> (String, u32, Vec<(&'static str, Lit)>, usize) {
            let solver = &self.encoder.solver;
            (
                format!("{:?}", solver.stats()),
                solver.num_vars(),
                solver.root_reason_kinds_for_test(),
                self.submitted().len(),
            )
        }

        /// The artifact of the clause in the SAT core, which keeps the literals that are not false
        /// at its root: of the unit they are, or of the clause stored for them.
        fn stored(&self, clause: &[Lit]) -> Option<ArtifactId> {
            let solver = &self.encoder.solver;
            let root = solver.root_reason_kinds_for_test();
            let kept: Vec<_> = clause
                .iter()
                .copied()
                .filter(|&literal| root.iter().all(|&(_, assigned)| assigned != !literal))
                .collect();
            kept.iter()
                .find_map(|&literal| solver.transient_unit_artifact_for_test(literal))
                .or_else(|| solver.transient_clause_artifact_for_test(&kept))
        }
    }

    /// The first lemma a worker of the base sends that has two literals or more and a witness
    /// step, with its clause over a worker's own literals.
    fn first_lemma(base: &WorkerBase, snapshot: &QuerySnapshot) -> (SharedLemma, Vec<Lit>) {
        let control = CheckControl::new(&CheckLimits::default());
        let lemma = sent_lemmas(base, snapshot, &control)
            .into_iter()
            .find(|lemma| {
                let TheoryPayload::QfUfOrderedConflict { steps, .. } = lemma.witness();
                lemma.clause().len() >= 2 && !steps.is_empty()
            })
            .unwrap();
        let literals = lemma
            .clause()
            .iter()
            .map(|literal| own_literal(base, snapshot, literal))
            .collect();
        (lemma, literals)
    }

    #[test]
    fn imported_lemma_enters_the_workers_own_stream_and_its_sat_core() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let (outbox, sent) = sync_channel(1);
        let exchange = LemmaExchange::exporting(&base, outbox);
        let mut worker = staged(&base, &snapshot, &control, exchange);
        let (checks, submitted) = (worker.witness_checks(), worker.submitted().len());
        assert_eq!(worker.stored(&literals), None);
        worker.import(lemma);
        assert_eq!(
            worker.imports(),
            ImportCounts {
                imported: 1,
                ..ImportCounts::default()
            }
        );
        // The checker judged the lemma once before the submission and once in it.
        assert_eq!(worker.witness_checks(), checks + 2);
        let clause: Vec<SatLiteral> = literals.iter().map(|&literal| literal.into()).collect();
        assert_eq!(
            worker.submitted()[submitted..],
            [(TransientSite::CallbackLemma, clause, true)]
        );
        assert!(worker.stored(&literals).is_some());
        // The lemma is the peer's: the worker sends it to no one.
        assert_eq!(sent.try_iter().count(), 0);
        let exchange = &worker.encoder.solver.certificate.structural_capture;
        assert_eq!(exchange.counts(), ExchangeCounts::default());
    }

    #[test]
    fn preflight_refuses_a_clause_outside_the_checkers_bindings_and_leaves_its_stream_open() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let mut worker = staged(&base, &snapshot, &control, LemmaExchange::over(&base));
        let unbound = Literal {
            atom: AtomRef::SatVariable(u32::MAX),
            positive: true,
        };
        let checker = &mut worker.encoder.solver.certificate.checker;
        assert_eq!(
            checker.preflight_theory_lemma(&vec![unbound].into(), lemma.witness()),
            Err(CertificateError::InvalidTheoryLemma)
        );
        worker.import(lemma);
        assert!(worker.stored(&literals).is_some());
    }

    #[test]
    fn imported_clause_is_valid_for_its_own_check_and_refused_by_the_next() {
        let (mut session, snapshot, control) =
            prepared_script(&format!("{DECLARATIONS}{SEARCHED_DEEP}"));
        let snapshot = Arc::new(snapshot);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let next = next_check(&mut session);
        let mut worker = staged(&base, &snapshot, &control, LemmaExchange::over(&base));
        worker.import(lemma);
        let artifact = worker.stored(&literals).unwrap();
        let metadata = worker.encoder.solver.artifact_metadata(artifact).unwrap();
        assert_eq!(
            metadata.validity(),
            &ValidityContext::SingleQuery(base.dag().single_query_key())
        );
        metadata.validate_for(&snapshot).unwrap();
        assert_eq!(
            metadata.validate_for(&next),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
    }

    #[test]
    fn answer_that_rests_on_an_import_is_valid_for_its_own_snapshot_only() {
        let (mut session, snapshot, control) =
            prepared_script(&format!("{DECLARATIONS}{SEARCHED_UNSAT}"));
        let snapshot = Arc::new(snapshot);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let inbox = preloaded(sent_lemmas(&base, &snapshot, &control));
        let next = next_check(&mut session);
        let exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let run = recorded_run(&base, &snapshot, &control, exchange);
        // The refutation rests on the import: the search meets no conflict of its own.
        assert_eq!(
            (run.imports.imported, run.stats.sat.theory_conflicts),
            (1, 0)
        );
        let (EngineAnswer::Unsat(ledger), Some(UnsatEvidenceLevel::Lemma)) = run.answer else {
            panic!("the run refutes with Lemma evidence");
        };
        ledger.validate_for(&snapshot).unwrap();
        assert_eq!(
            ledger.validate_for(&next),
            Err(ArtifactError::AnswerContextMismatch)
        );
    }

    /// Hands a packet crafted from the peer's genuine lemma to a worker. The worker drops it,
    /// judged by its checker or not, with its SAT core and its sink as they were, and takes the
    /// genuine lemma afterwards: its stream is still open.
    fn assert_dropped(craft: impl FnOnce(&SharedLemma) -> SharedLemma, judged: bool) {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let mut worker = staged(&base, &snapshot, &control, LemmaExchange::over(&base));
        let (marks, checks) = (worker.marks(), worker.witness_checks());
        worker.import(craft(&lemma));
        assert_eq!(worker.marks(), marks);
        assert_eq!(worker.witness_checks() - checks, usize::from(judged));
        let dropped = ImportCounts {
            refused: u64::from(judged),
            foreign: u64::from(!judged),
            ..ImportCounts::default()
        };
        assert_eq!(worker.imports(), dropped);
        worker.import(lemma);
        assert_eq!(
            worker.imports(),
            ImportCounts {
                imported: 1,
                ..dropped
            }
        );
        assert!(worker.stored(&literals).is_some());
    }

    #[test]
    fn permuted_packet_is_refused_by_the_receivers_checker_with_every_count_unchanged() {
        assert_dropped(permuted, true);
    }

    #[test]
    fn colliding_packet_is_refused_by_the_receivers_checker_with_every_count_unchanged() {
        assert_dropped(colliding, true);
    }

    #[test]
    fn packet_with_a_flipped_literal_a_reordered_clause_or_a_shortened_witness_is_refused() {
        assert_dropped(
            |lemma| recrafted(lemma, |clause| clause[0].negated ^= true),
            true,
        );
        assert_dropped(|lemma| recrafted(lemma, <[_]>::reverse), true);
        assert_dropped(shortened, true);
    }

    #[test]
    fn packet_over_an_atom_of_another_base_is_dropped_before_the_checker() {
        let alien = alien_atom(SEARCHED_DEEP);
        assert_dropped(
            |lemma| recrafted(lemma, |clause| clause[0].atom = alien),
            false,
        );
    }

    #[test]
    fn lemma_whose_submission_the_checker_rejects_reaches_no_sat_core() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let mut worker = staged(&base, &snapshot, &control, LemmaExchange::over(&base));
        let marks = worker.marks();
        // The fault corrupts the witness inside the submission, after the judgement before it.
        super::super::CERTIFICATE_FAULT.set(Some("euf"));
        worker.import(lemma);
        super::super::CERTIFICATE_FAULT.set(None);
        assert_eq!(
            worker.imports(),
            ImportCounts {
                refused: 1,
                ..ImportCounts::default()
            }
        );
        assert_eq!(worker.stored(&literals), None);
        assert_eq!(worker.marks().0, marks.0);
        assert!(worker.encoder.solver.certificate.failed());
    }

    #[test]
    fn lemma_that_arrives_at_a_poll_ends_the_slice_and_is_imported() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let lemmas = sent_lemmas(&base, &snapshot, &control);
        assert!(lemmas.len() > 1);
        let (outbox, inbox) = sync_channel(lemmas.len());
        let exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let mut worker = staged(&base, &snapshot, &control, exchange);
        let mut waiting = lemmas.iter().map(copy);
        let mut polls = 0;
        let result = worker.search(&mut || {
            polls += 1;
            for lemma in waiting.by_ref() {
                outbox.try_send(lemma).unwrap();
            }
            false
        });
        assert_eq!(result, SolveResult::Sat);
        assert_eq!(
            worker.imports(),
            ImportCounts {
                imported: lemmas.len() as u64,
                ..ImportCounts::default()
            }
        );
        // The poll that ended the first slice, and the poll that let the next slice end.
        assert_eq!(polls, 2);
        assert!(matches!(
            outbox.try_send(copy(&lemmas[0])),
            Err(TrySendError::Disconnected(_))
        ));
    }

    /// A Boolean pigeonhole refutation long enough for polls in the middle of the search, then
    /// the equalities of `SEARCHED_DEEP`, whose conflicts give the lemmas to send.
    fn long_search() -> String {
        let (pigeons, holes) = (8, 7);
        let mut script = String::new();
        for pigeon in 0..pigeons {
            for hole in 0..holes {
                script += &format!("(declare-const x{pigeon}y{hole} Bool)");
            }
        }
        for pigeon in 0..pigeons {
            let places: String = (0..holes)
                .map(|hole| format!(" x{pigeon}y{hole}"))
                .collect();
            script += &format!("(assert (or{places}))");
        }
        for hole in 0..holes {
            for first in 0..pigeons {
                for second in first + 1..pigeons {
                    script +=
                        &format!("(assert (or (not x{first}y{hole}) (not x{second}y{hole})))");
                }
            }
        }
        script + SEARCHED_DEEP
    }

    #[test]
    fn lemma_that_arrives_in_the_middle_of_a_search_is_imported_before_the_search_goes_on() {
        let (snapshot, control) = prepared(&long_search());
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let (lemma, literals) = first_lemma(&base, &snapshot);
        let (outbox, inbox) = sync_channel(1);
        let exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let mut worker = staged(&base, &snapshot, &control, exchange);
        let mut waiting = Some(lemma);
        let mut polls = 0;
        let result = worker.search(&mut || {
            polls += 1;
            if let Some(lemma) = waiting.take() {
                outbox.try_send(lemma).unwrap();
            }
            false
        });
        assert_eq!(result, SolveResult::Unsat);
        assert_eq!(
            worker.imports(),
            ImportCounts {
                imported: 1,
                ..ImportCounts::default()
            }
        );
        let clause: Vec<SatLiteral> = literals.iter().map(|&literal| literal.into()).collect();
        let taken = (TransientSite::CallbackLemma, clause, true);
        let at = worker
            .submitted()
            .iter()
            .position(|entry| *entry == taken)
            .unwrap();
        let (before, after) = worker.submitted().split_at(at);
        let learned = |entries: &[(TransientSite, Vec<SatLiteral>, bool)]| {
            entries
                .iter()
                .filter(|(site, ..)| *site == TransientSite::LearnedClause)
                .count()
        };
        // The search learned clauses before the lemma came and went on learning after it.
        assert!(learned(before) > 0 && learned(after) > 0);
        assert!(polls > 1);
    }

    #[test]
    fn stop_ends_the_search_before_a_waiting_lemma_is_taken() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        let lemmas = sent_lemmas(&base, &snapshot, &control);
        let (outbox, inbox) = sync_channel(lemmas.len());
        let exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let mut worker = staged(&base, &snapshot, &control, exchange);
        let mut waiting = lemmas.iter().map(copy);
        let result = worker.search(&mut || {
            for lemma in waiting.by_ref() {
                outbox.try_send(lemma).unwrap();
            }
            true
        });
        assert_eq!(result, SolveResult::Unknown);
        assert!(matches!(
            worker.encoder.solver.unknown_reason(),
            Some(SolveUnknown::Stopped)
        ));
        assert_eq!(worker.imports(), ImportCounts::default());
    }

    #[test]
    fn worker_imports_its_peers_lemmas_before_its_first_slice_and_searches_less() {
        let mut statuses = Vec::new();
        for script in [SEARCHED_UNSAT, SEARCHED_DEEP] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let fresh = recorded_run(&base, &snapshot, &control, LemmaExchange::over(&base));
            let lemmas = sent_lemmas(&base, &snapshot, &control);
            let inbox = preloaded(lemmas.iter().map(copy).collect());
            let exchange = LemmaExchange::over(&base).with_inbox(inbox);
            let taker = recorded_run(&base, &snapshot, &control, exchange);
            assert_eq!(
                taker.imports,
                ImportCounts {
                    imported: lemmas.len() as u64,
                    ..ImportCounts::default()
                },
                "{script}"
            );
            let taken = |run: &RecordedRun| {
                run.transient
                    .iter()
                    .filter(|(site, _, theory)| *site == TransientSite::CallbackLemma && *theory)
                    .count()
            };
            assert_eq!(
                (taken(&fresh), taken(&taker)),
                (0, lemmas.len()),
                "{script}"
            );
            assert!(
                taker.stats.sat.theory_conflicts < fresh.stats.sat.theory_conflicts,
                "{script}"
            );
            let status = decided(&snapshot, fresh.answer).is_some();
            assert_eq!(
                decided(&snapshot, taker.answer).is_some(),
                status,
                "{script}"
            );
            statuses.push(status);
        }
        assert_eq!(statuses, [false, true]);
    }

    #[test]
    fn worker_takes_the_lemmas_that_arrive_during_its_search() {
        let (snapshot, control) = prepared(SEARCHED_DEEP);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        // A lemma sent back a second time would keep this run in its search: the limit ends it.
        let limited = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(120)),
            ..CheckLimits::default()
        });
        let (outbox, inbox) = sync_channel(1 << 10);
        let exchange = LemmaExchange::exporting(&base, outbox).with_inbox(inbox);
        let looped = recorded_run(&base, &snapshot, &limited, exchange);
        assert!(looped.counts.sent > 1);
        assert_eq!(
            looped.imports,
            ImportCounts {
                imported: looped.counts.sent,
                ..ImportCounts::default()
            }
        );
        assert!(decided(&snapshot, looped.answer).is_some());
    }

    #[test]
    fn dropped_packets_leave_a_run_that_equals_a_fresh_one() {
        for script in [SEARCHED_UNSAT, SEARCHED_DEEP] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let fresh = recorded_run(&base, &snapshot, &control, LemmaExchange::over(&base));
            let lemmas = sent_lemmas(&base, &snapshot, &control);
            let alien = alien_atom(script);
            let packets: Vec<_> = lemmas
                .iter()
                .flat_map(|lemma| {
                    [
                        permuted(lemma),
                        colliding(lemma),
                        recrafted(lemma, |clause| clause[0].atom = alien),
                    ]
                })
                .collect();
            let exchange = LemmaExchange::over(&base).with_inbox(preloaded(packets));
            let run = recorded_run(&base, &snapshot, &control, exchange);
            let judged = 2 * lemmas.len();
            assert_eq!(
                run.imports,
                ImportCounts {
                    imported: 0,
                    refused: judged as u64,
                    foreign: lemmas.len() as u64,
                },
                "{script}"
            );
            assert_eq!(
                run.witness_checks,
                fresh.witness_checks + judged,
                "{script}"
            );
            assert_eq!(run.transient, fresh.transient, "{script}");
            assert_eq!(
                format!("{:?}", run.stats.sat),
                format!("{:?}", fresh.stats.sat),
                "{script}"
            );
            assert_eq!(
                decided(&snapshot, run.answer),
                decided(&snapshot, fresh.answer),
                "{script}"
            );
        }
    }

    #[test]
    fn worker_decides_with_its_own_evidence_after_refusals_and_imports() {
        for script in [SEARCHED_UNSAT, SEARCHED_DEEP] {
            let (snapshot, control) = prepared(script);
            let base = build_worker_base(snapshot.clone(), &control).unwrap();
            let status = decided(
                &snapshot,
                solve_checked(&snapshot, &control, &mut EngineStats::default()),
            )
            .is_some();
            let lemmas = sent_lemmas(&base, &snapshot, &control);
            let alien = alien_atom(script);
            let packets: Vec<_> = lemmas
                .iter()
                .flat_map(|lemma| {
                    [
                        permuted(lemma),
                        copy(lemma),
                        colliding(lemma),
                        recrafted(lemma, |clause| clause[0].atom = alien),
                    ]
                })
                .collect();
            let exchange = LemmaExchange::over(&base).with_inbox(preloaded(packets));
            let run = recorded_run(&base, &snapshot, &control, exchange);
            let genuine = lemmas.len() as u64;
            assert_eq!(
                run.imports,
                ImportCounts {
                    imported: genuine,
                    refused: 2 * genuine,
                    foreign: genuine,
                },
                "{script}"
            );
            // `decided` accepts an UNSAT answer only with Lemma evidence and a valid ledger.
            assert_eq!(decided(&snapshot, run.answer).is_some(), status, "{script}");
        }
    }

    #[test]
    fn check_that_records_proofs_keeps_one_worker() {
        let (snapshot, _) = prepared(SEARCHED_UNSAT);
        assert_eq!(worker_count(&snapshot, UnsatEvidenceLevel::Trusted), 2);
        assert_eq!(worker_count(&snapshot, UnsatEvidenceLevel::Lemma), 2);
        assert_eq!(worker_count(&snapshot, UnsatEvidenceLevel::Full), 1);
        #[cfg(feature = "proofs")]
        {
            let mut session = Session::try_with_config(crate::query::SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..Default::default()
            })
            .unwrap();
            let mut reader = SExprReader::new("worker.smt2");
            reader.feed(DECLARATIONS.as_bytes()).unwrap();
            reader.finish();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                execute(&mut session, form, CheckLimits::default()).unwrap();
            }
            let snapshot = next_check(&mut session);
            assert_eq!(worker_count(&snapshot, UnsatEvidenceLevel::Lemma), 1);
        }
    }
}
