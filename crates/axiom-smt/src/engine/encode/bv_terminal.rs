//! Checked terminal solving of the exact CNF accepted by the BV bit-blast checker.
//!
//! The Boolean snapshot here describes that CNF, not the original BV query. The
//! compose caller checks the source and operation bindings before calling us.

use super::*;
use crate::certify::bitblast::{AcceptedBitBlast, BitBlast};
#[cfg(test)]
use crate::certify::TransientSite;
use crate::certify::{CertificateError, TransientCertificateFailure, TransientEvidence};
#[cfg(test)]
use crate::check_control::ResourceKind;
use crate::query::{Logic, SessionConfig};
use crate::session::Session;
use crate::term::Term;
use std::cell::Cell;

mod bve_check;
mod model;
pub(crate) use model::propose;

/// Whether the terminal runs bounded variable elimination before search.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Elimination {
    /// A single query pays elimination once, before search.
    #[default]
    Run,
    /// As `Run`, with the eliminated search's first slice [`CORE_ELIMINATED_SEARCH_POLLS`], and as
    /// `Skip` on a CNF above [`CORE_ELIMINATION_CLAUSES`]: an Unsat Core check's probes and
    /// self-check re-solve the query inside one track budget.
    Bounded,
    /// The terminal searches the exact original CNF. Incremental SAT solvers eliminate at most
    /// once per session (MiniSat's `turn_off_simp`): repeating elimination on each of a
    /// session's many checks costs more than their searches save.
    Skip,
}

/// Solver polls (one per 1,000 conflicts or 100,000 propagations) of the eliminated CNF's first
/// search slice. Elimination can make a search far harder (vlsat3_a81: unsolved in 700 s against
/// 17 s without it), and either CNF can be the faster one, so after this slice the terminal
/// alternates fresh searches of the exact original CNF and the eliminated one, each slice twice
/// the one before: neither search is abandoned at any time limit, and the answer costs a bounded
/// multiple of the faster search.
const ELIMINATED_SEARCH_POLLS: u64 = 10_000;

/// The first slice under [`Elimination::Bounded`]. Every core probe and self-check pays it again
/// on a file where elimination hurts (vlsat3_a64: no core under the single-query slice).
const CORE_ELIMINATED_SEARCH_POLLS: u64 = 2_000;

/// Clauses above which [`Elimination::Bounded`] searches the exact original CNF without
/// eliminating. On a CNF this large the elimination plan, its checked prefix and the capped
/// eliminated search cost minutes before the fallback search even starts, and every core pass
/// re-solves the query (vlsat3_a67, 16.9 million clauses: about 300 s of a 600 s check, leaving
/// the core hint too little of the track budget). The largest CNF below it measured in the 2026
/// Unsat Core QF_Bitvec selection has 14.7 million clauses.
const CORE_ELIMINATION_CLAUSES: usize = 15_500_000;

#[derive(Clone, Copy)]
struct Cnf<'a> {
    num_vars: u32,
    clauses: crate::certify::bitblast::ClauseView<'a, SatLiteral>,
    excluded: &'a [Var],
}

impl<'a> From<&'a BitBlast<u32>> for Cnf<'a> {
    fn from(payload: &'a BitBlast<u32>) -> Self {
        Self {
            num_vars: payload.num_vars,
            clauses: crate::certify::bitblast::ClauseView::Flat(&payload.clauses),
            excluded: &[],
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Reason {
    Stopped(StopReason),
    Certificate(TransientCertificateFailure),
    Artifact(super::super::artifact::ArtifactError),
    Incomplete,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    Sat(Vec<LBool>),
    CheckedUnsat,
    Unknown(Reason),
}

/// The elimination plan, reduced clauses and eliminated variables of a decided check, which
/// nothing reads after its answer.
pub(crate) type BveRemains = (sat::bve::Plan, Vec<Vec<SatLiteral>>, Vec<Var>);

pub(crate) struct TerminalResult {
    pub(crate) outcome: Outcome,
    /// Kept for the caller to free after the answer; `None` unless the check decided.
    pub(crate) remains: Option<BveRemains>,
    accepted_unsat: Option<Box<AcceptedUnsat>>,
    /// All certificate preparation, submissions, receipts and finalization.
    pub(crate) check_ns: u128,
    /// SAT search wall time less the synchronous certificate callback time.
    pub(crate) search_ns: u128,
    search_started: bool,
    /// The search spent its poll cap without an answer.
    capped: bool,
    #[cfg(test)]
    pub(crate) decisions: u64,
    #[cfg(test)]
    pub(crate) conflicts: u64,
    #[cfg(test)]
    pub(crate) bve_variables: usize,
    #[cfg(test)]
    pub(crate) bve_prefix_checked: bool,
    #[cfg(test)]
    pub(crate) bve_fallback: bool,
}

/// The checker's accepted final step together with the Boolean capture it refutes.
#[derive(Debug)]
pub(crate) struct AcceptedUnsat {
    receipt: crate::certify::AcceptedFinal,
    snapshot: QuerySnapshot,
}

impl AcceptedUnsat {
    /// Whether the final step refutes its own capture at `Lemma` level.
    pub(crate) fn validates(&self) -> bool {
        self.receipt
            .matches(&self.snapshot, UnsatEvidenceLevel::Lemma)
    }
}

/// [`Outcome`] whose UNSAT carries the accepted receipt.
pub(crate) enum CertifiedOutcome {
    Sat(Vec<LBool>),
    Unsat(Box<AcceptedUnsat>),
    Unknown(Reason),
}

/// [`TerminalResult`] with a [`CertifiedOutcome`].
pub(crate) struct CertifiedTerminalResult {
    pub(crate) outcome: CertifiedOutcome,
    /// Kept for the caller to free after the answer; `None` unless the check decided.
    pub(crate) remains: Option<BveRemains>,
    pub(crate) check_ns: u128,
    pub(crate) search_ns: u128,
    #[cfg(test)]
    pub(crate) decisions: u64,
    #[cfg(test)]
    pub(crate) conflicts: u64,
    #[cfg(test)]
    pub(crate) bve_variables: usize,
    #[cfg(test)]
    pub(crate) bve_prefix_checked: bool,
    #[cfg(test)]
    pub(crate) bve_fallback: bool,
}

/// [`solve`] whose UNSAT is published only with a receipt that validates.
pub(crate) fn solve_certified(
    accepted: &AcceptedBitBlast<u32>,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    elimination: Elimination,
    control: &CheckControl,
    #[cfg(test)] progress: fn(&'static str),
) -> CertifiedTerminalResult {
    #[cfg(test)]
    if UNCHECKED_UNSAT.get() {
        return finish_certified(solve_with_fault(
            accepted,
            payload,
            frozen,
            control,
            Fault::SkipFinal,
            progress,
        ));
    }
    let terminal = solve(
        accepted,
        payload,
        frozen,
        elimination,
        control,
        #[cfg(test)]
        progress,
    );
    finish_certified(terminal)
}

fn finish_certified(terminal: TerminalResult) -> CertifiedTerminalResult {
    let outcome = match terminal.outcome {
        Outcome::Sat(model) => CertifiedOutcome::Sat(model),
        Outcome::CheckedUnsat => match terminal.accepted_unsat {
            Some(receipt) if receipt.validates() => CertifiedOutcome::Unsat(receipt),
            _ => CertifiedOutcome::Unknown(rejected()),
        },
        Outcome::Unknown(reason) => CertifiedOutcome::Unknown(reason),
    };
    CertifiedTerminalResult {
        outcome,
        remains: terminal.remains,
        check_ns: terminal.check_ns,
        search_ns: terminal.search_ns,
        #[cfg(test)]
        decisions: terminal.decisions,
        #[cfg(test)]
        conflicts: terminal.conflicts,
        #[cfg(test)]
        bve_variables: terminal.bve_variables,
        #[cfg(test)]
        bve_prefix_checked: terminal.bve_prefix_checked,
        #[cfg(test)]
        bve_fallback: terminal.bve_fallback,
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum Fault {
    #[default]
    None,
    AlterLearned,
    SkipFinal,
    EncodingOutOfSet,
    UnfinishedEncoding,
    RejectTerminal,
    StopDuringCheck,
    RejectAndStop,
    ForeignLedger,
}

#[cfg(test)]
thread_local! {
    static UNCHECKED_UNSAT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SKIPPED_UNSAT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(crate) fn plant_unchecked_unsat(enabled: bool) {
    UNCHECKED_UNSAT.set(enabled);
    SKIPPED_UNSAT.set(false);
}

#[cfg(test)]
pub(crate) fn skipped_unsat() -> bool {
    SKIPPED_UNSAT.get()
}

struct BooleanInput {
    snapshot: QuerySnapshot,
    atoms: Vec<Term>,
    declarations: Vec<Declaration>,
    negative: Vec<Option<Term>>,
}

fn rejected() -> Reason {
    Reason::Certificate(TransientCertificateFailure::rejected(
        CertificateError::InvalidDefinition,
    ))
}

fn poll(control: &CheckControl) -> Result<(), Reason> {
    control.poll().map_err(Reason::Stopped)
}

fn memory_stop(control: &CheckControl) -> Reason {
    Reason::Stopped(
        control
            .exhaust(crate::check_control::ResourceKind::Memory)
            .expect_err("allocation failure stops the check"),
    )
}

fn buffer<T>(capacity: usize, control: &CheckControl) -> Result<Vec<T>, Reason> {
    poll(control)?;
    let mut result = Vec::new();
    result
        .try_reserve(capacity)
        .map_err(|_| memory_stop(control))?;
    Ok(result)
}

/// Capture through the ordinary Session API under the caller's original clock.
fn boolean_input(payload: &BitBlast<u32>, control: &CheckControl) -> Result<BooleanInput, Reason> {
    capture_cnf(payload.into(), control)
}

fn capture_cnf(payload: Cnf<'_>, control: &CheckControl) -> Result<BooleanInput, Reason> {
    // A bit-vector logic's capture keeps no generic IR beside its term table, which is all the
    // terminal, its checker and its receipt read.
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    })
    .expect("context IDs exhausted");
    let mut atoms = buffer(payload.num_vars as usize, control)?;
    let mut declarations = buffer(payload.num_vars as usize, control)?;
    let mut negative = vec![None; payload.num_vars as usize];
    for variable in 0..payload.num_vars {
        poll(control)?;
        let declaration = session
            .declare(format!("bv-cnf-{variable}"), &[], session.bool_sort())
            .map_err(|_| Reason::Incomplete)?;
        atoms.push(
            session
                .apply(declaration, &[])
                .map_err(|_| Reason::Incomplete)?,
        );
        declarations.push(declaration);
    }
    let mut terms = Vec::new();
    for clause in payload.clauses {
        poll(control)?;
        terms.clear();
        for literal in clause {
            poll(control)?;
            let atom = *atoms.get(literal.variable as usize).ok_or_else(rejected)?;
            let term = if literal.positive {
                atom
            } else if let Some(term) = negative[literal.variable as usize] {
                term
            } else {
                let term = session
                    .construct(Operator::Not, &[atom])
                    .map_err(|_| Reason::Incomplete)?;
                negative[literal.variable as usize] = Some(term);
                term
            };
            terms.push(term);
        }
        let term = match terms.as_slice() {
            [] => session.construct(Operator::BoolConst(false), &[]),
            [term] => Ok(*term),
            _ => session.construct(Operator::Or, &terms),
        }
        .map_err(|_| Reason::Incomplete)?;
        session.assert(term, None).map_err(|_| Reason::Incomplete)?;
    }
    poll(control)?;
    let (limits, capture_control) = control.capture_control();
    let prepared = session
        .prepare_controlled_query_inputs_with_control(&[], limits, capture_control)
        .map_err(|_| Reason::Incomplete)?;
    let (snapshot, _) = prepared.into_ready().map_err(Reason::Stopped)?;
    poll(control)?;
    Ok(BooleanInput {
        snapshot,
        atoms,
        declarations,
        negative,
    })
}

/// This adapter keeps the existing Lemma checker and its zero-sized SAT policy.
/// The per-callback receipt additionally binds accepted evidence to the raw
/// clause SAT is about to consume; it does not check CDCL entailment.
struct BvSink<'a> {
    inner: CheckingCertificate<'a>,
    // The planted stop must still reach the caller if the checker-control
    // binding is deliberately removed by a counterfactual test.
    #[cfg(test)]
    control: &'a CheckControl,
    check_ns: u128,
    #[cfg(test)]
    fault: Fault,
}

impl sat::certificate::ProofPolicy for BvSink<'_> {
    type ProofClauses = sat::certificate::NoLrat;
}

impl TransientCertificateSink for BvSink<'_> {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    const PLACED_PROPAGATION: bool = false;

    #[allow(clippy::disallowed_methods, reason = "R B150")]
    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Self::Failure> {
        #[allow(clippy::disallowed_methods, reason = "R B149")]
        let started = Instant::now();
        let raw = evidence.clause.clone();
        #[cfg(test)]
        let evidence = {
            let mut candidate = evidence;
            if candidate.site == TransientSite::LearnedClause && self.fault == Fault::AlterLearned {
                if let Some(literal) = candidate.clause.first_mut() {
                    literal.positive = !literal.positive;
                }
            }
            candidate
        };
        let submitted = evidence.clause.clone();
        #[cfg(test)]
        let veto = evidence.site == TransientSite::TerminalConflict
            && matches!(self.fault, Fault::RejectTerminal | Fault::RejectAndStop);
        #[cfg(test)]
        if self.fault == Fault::StopDuringCheck || (self.fault == Fault::RejectAndStop && veto) {
            let _ = self.control.exhaust(ResourceKind::Steps);
        }
        let mut result = self.inner.check_transient(evidence);
        // A well-formed trusted learned clause can still be the wrong native
        // clause. Compare its acceptance receipt before SAT consumes the raw one.
        let mismatch = submitted != raw;
        #[cfg(test)]
        let mismatch = mismatch || veto;
        if result.is_ok() && mismatch {
            let error = CertificateError::InvalidTrustedLearnedClause;
            self.inner.failed.set(true);
            self.inner.failure = Some(CertificateOutcome::Rejected(error));
            result = Err(TransientCertificateFailure::rejected(error));
        }
        #[cfg(test)]
        if veto {
            let error = CertificateError::InvalidTrustedLearnedClause;
            self.inner.failed.set(true);
            self.inner.failure = Some(CertificateOutcome::Rejected(error));
            result = Err(TransientCertificateFailure::rejected(error));
        }
        self.check_ns += started.elapsed().as_nanos();
        result
    }
}

#[cfg(test)]
fn prepare_solver<'a>(
    input: &'a BooleanInput,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    control: &'a CheckControl,
    #[cfg(test)] fault: Fault,
) -> Result<Solver<super::super::theory::NoTheory, BvSink<'a>>, Reason> {
    prepare_cnf_solver(input, payload.into(), frozen, control, fault)
}

fn prepare_cnf_solver<'a>(
    input: &'a BooleanInput,
    payload: Cnf<'_>,
    frozen: &[Var],
    control: &'a CheckControl,
    #[cfg(test)] fault: Fault,
) -> Result<Solver<super::super::theory::NoTheory, BvSink<'a>>, Reason> {
    if input.snapshot.assertions().len() != payload.clauses.len()
        || !input.snapshot.assumptions().is_empty()
        || input.atoms.len() != payload.num_vars as usize
        || input.declarations.len() != payload.num_vars as usize
        || input.negative.len() != payload.num_vars as usize
    {
        return Err(rejected());
    }
    let mut certificate = CheckingCertificate::new(&input.snapshot);
    certificate.control = Some(control);
    poll(control)?;
    let aliases = input.negative.iter().flatten().count();
    certificate
        .checker
        .reserve_sat_bindings(input.atoms.len() + aliases)
        .map_err(|_| memory_stop(control))?;
    for (variable, &atom) in input.atoms.iter().enumerate() {
        poll(control)?;
        let term = if input.snapshot.contains_term(atom) {
            TermRef::Original(atom)
        } else {
            certificate
                .fresh_term(
                    input.snapshot.bool_sort(),
                    Operator::Apply(input.declarations[variable]),
                    Box::new([]),
                )
                .ok_or_else(|| certificate_reason(&certificate))?
        };
        if !certificate.atom(term, Var(variable as u32).pos()) {
            return Err(certificate_reason(&certificate));
        }
        if let Some(negative) = input.negative[variable] {
            if !certificate.alias(TermRef::Original(negative), Var(variable as u32).neg()) {
                return Err(certificate_reason(&certificate));
            }
        }
    }
    let mut solver = Solver::new_with_certificate(
        super::super::theory::NoTheory,
        BvSink {
            inner: certificate,
            #[cfg(test)]
            control,
            check_ns: 0,
            #[cfg(test)]
            fault,
        },
    );
    let artifact = solver
        .admit_artifact(
            &input.snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(&input.snapshot),
                ValidityContext::Local,
            )
            .map_err(|_| rejected())?,
        )
        .map_err(|_| rejected())?;
    solver
        .set_artifact_context(artifact, artifact)
        .map_err(|_| rejected())?;
    for _ in 0..payload.num_vars {
        poll(control)?;
        solver.new_var();
    }
    for &variable in frozen {
        poll(control)?;
        if variable.0 >= payload.num_vars {
            return Err(rejected());
        }
        solver.freeze_var(variable);
    }
    #[allow(
        clippy::unused_enumerate_index,
        reason = "the root ordinal is used only by test fault injection"
    )]
    for (_ordinal, (root, clause)) in input
        .snapshot
        .assertions()
        .iter()
        .zip(payload.clauses)
        .enumerate()
    {
        poll(control)?;
        let clause: Vec<_> = clause
            .iter()
            .map(|literal| Var(literal.variable).lit(!literal.positive))
            .collect();
        let step = solver
            .certificate
            .inner
            .builder
            .step(CertificateRule::SatRootLowering {
                occurrence: InputOccurrence::Assertion(root.id),
                clauses: vec![sat_clause(&clause)].into_boxed_slice(),
            });
        let handle = solver
            .certificate
            .inner
            .submit_clauses(step, ClauseSource::OriginalAssertion)
            .ok_or_else(|| certificate_reason(&solver.certificate.inner))?;
        solver.certificate.inner.roots.push(handle);
        #[cfg(test)]
        {
            solver.certificate.inner.counts.roots += 1;
            solver.certificate.inner.counts.lowered_roots += 1;
        }
        #[cfg(test)]
        if fault == Fault::UnfinishedEncoding && _ordinal + 1 == payload.clauses.len() {
            break;
        }
        #[cfg(test)]
        let clause = {
            let mut clause = clause;
            if fault == Fault::EncodingOutOfSet && _ordinal == 0 {
                if let Some(literal) = clause.first_mut() {
                    *literal = !*literal;
                } else {
                    clause.push(Var(payload.num_vars).pos());
                }
            }
            clause
        };
        if !solver.certificate.inner.before_clause(
            &clause,
            ClauseSource::OriginalAssertion,
            artifact,
        ) {
            return Err(certificate_reason(&solver.certificate.inner));
        }
        solver
            .add_clause_with_artifact(&clause, artifact)
            .map_err(|_| rejected())?;
    }
    if !solver.certificate.inner.ready_for_search() {
        return Err(certificate_reason(&solver.certificate.inner));
    }
    if !payload.excluded.is_empty() {
        if !solver
            .exclude_eliminated_variables(payload.excluded, control)
            .map_err(Reason::Stopped)?
        {
            return Err(Reason::Incomplete);
        }
        solver.focus_reduced_search();
    }
    Ok(solver)
}

fn certificate_reason(certificate: &CheckingCertificate<'_>) -> Reason {
    let (answer, _) = certificate.finish_answer(EngineAnswer::Incomplete);
    match answer {
        EngineAnswer::CertificateFailure(error) => Reason::Certificate(error),
        EngineAnswer::Stopped(reason) => Reason::Stopped(reason),
        _ => Reason::Certificate(TransientCertificateFailure::MISSING_PAYLOAD),
    }
}

pub(crate) fn solve(
    accepted: &AcceptedBitBlast<u32>,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    elimination: Elimination,
    control: &CheckControl,
    #[cfg(test)] progress: fn(&'static str),
) -> TerminalResult {
    #[allow(clippy::disallowed_methods, reason = "R B151")]
    let started = Instant::now();
    #[allow(clippy::disallowed_methods, reason = "R B152")]
    if let Err(reason) = poll(control) {
        return unknown_terminal(reason, started.elapsed().as_nanos());
    }
    #[allow(clippy::disallowed_methods, reason = "R B153")]
    if !accepted.matches(payload) {
        return unknown_terminal(rejected(), started.elapsed().as_nanos());
    }
    match eliminates(elimination, payload.clauses.len()) {
        Elimination::Run | Elimination::Bounded => solve_bve_within(
            payload,
            frozen,
            eliminated_search_polls(elimination),
            control,
            #[cfg(test)]
            BveFault::None,
            #[cfg(test)]
            progress,
        ),
        Elimination::Skip => solve_cnf(
            payload.into(),
            frozen,
            control,
            None,
            #[cfg(test)]
            Fault::None,
            #[cfg(test)]
            progress,
        ),
    }
}

#[cfg(test)]
pub(crate) fn solve_with_fault(
    accepted: &AcceptedBitBlast<u32>,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    control: &CheckControl,
    fault: Fault,
    progress: fn(&'static str),
) -> TerminalResult {
    solve_inner(accepted, payload, frozen, control, fault, progress)
}

#[cfg(test)]
fn solve_inner(
    accepted: &AcceptedBitBlast<u32>,
    payload: &BitBlast<u32>,
    frozen: &[Var],
    control: &CheckControl,
    #[cfg(test)] fault: Fault,
    #[cfg(test)] progress: fn(&'static str),
) -> TerminalResult {
    let started = Instant::now();
    if let Err(reason) = poll(control) {
        return unknown_terminal(reason, started.elapsed().as_nanos());
    }
    if !accepted.matches(payload) {
        return unknown_terminal(rejected(), started.elapsed().as_nanos());
    }
    solve_cnf(
        payload.into(),
        frozen,
        control,
        None,
        #[cfg(test)]
        fault,
        #[cfg(test)]
        progress,
    )
}

fn unknown_terminal(reason: Reason, check_ns: u128) -> TerminalResult {
    TerminalResult {
        outcome: Outcome::Unknown(reason),
        remains: None,
        accepted_unsat: None,
        check_ns,
        search_ns: 0,
        search_started: false,
        capped: false,
        #[cfg(test)]
        decisions: 0,
        #[cfg(test)]
        conflicts: 0,
        #[cfg(test)]
        bve_variables: 0,
        #[cfg(test)]
        bve_prefix_checked: false,
        #[cfg(test)]
        bve_fallback: false,
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Eq, PartialEq)]
enum BveFault {
    None,
    MissingHint,
    SkipReconstruction,
    InvalidExclusion,
    /// Holds every eliminated slice at this many polls.
    SearchPolls(u64),
    /// Holds every original slice at this many polls.
    OriginalPolls(u64),
}

/// The poll cap of the eliminated search's first slice under `elimination`.
fn eliminated_search_polls(elimination: Elimination) -> u64 {
    match elimination {
        Elimination::Bounded => CORE_ELIMINATED_SEARCH_POLLS,
        Elimination::Run | Elimination::Skip => ELIMINATED_SEARCH_POLLS,
    }
}

/// The elimination a CNF of `clauses` clauses gets under `elimination`: [`Elimination::Bounded`]
/// above [`CORE_ELIMINATION_CLAUSES`] skips it.
fn eliminates(elimination: Elimination, clauses: usize) -> Elimination {
    match elimination {
        Elimination::Bounded if clauses > CORE_ELIMINATION_CLAUSES => Elimination::Skip,
        elimination => elimination,
    }
}

/// Whether the terminal searches the exact original CNF after the eliminated one: that CNF was
/// refused before search, or its search spent the poll cap without an answer.
fn searches_the_original(result: &TerminalResult) -> bool {
    matches!(result.outcome, Outcome::Unknown(Reason::Incomplete))
        && (!result.search_started || result.capped)
}

/// Whether a search ended only because it spent its slice's polls.
fn slice_spent(result: &TerminalResult) -> bool {
    matches!(result.outcome, Outcome::Unknown(Reason::Incomplete)) && result.capped
}

/// The poll cap of the slice after one of `polls`.
fn next_slice(polls: u64) -> u64 {
    polls.saturating_mul(2).max(1)
}

#[cfg(test)]
fn solve_bve(
    payload: &BitBlast<u32>,
    frozen: &[Var],
    control: &CheckControl,
    fault: BveFault,
    progress: fn(&'static str),
) -> TerminalResult {
    solve_bve_within(
        payload,
        frozen,
        ELIMINATED_SEARCH_POLLS,
        control,
        fault,
        progress,
    )
}

/// Eliminates, then searches the eliminated CNF for at most `polls` solver polls, then the exact
/// original CNF and the eliminated one in turn, each slice twice the one before.
fn solve_bve_within(
    payload: &BitBlast<u32>,
    frozen: &[Var],
    polls: u64,
    control: &CheckControl,
    #[cfg(test)] fault: BveFault,
    #[cfg(test)] progress: fn(&'static str),
) -> TerminalResult {
    solve_bve_using(
        payload,
        frozen,
        polls,
        control,
        model::Search::Checked,
        #[cfg(test)]
        fault,
        #[cfg(test)]
        progress,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_bve_using(
    payload: &BitBlast<u32>,
    frozen: &[Var],
    polls: u64,
    control: &CheckControl,
    search: model::Search,
    #[cfg(test)] fault: BveFault,
    #[cfg(test)] progress: fn(&'static str),
) -> TerminalResult {
    #[allow(clippy::disallowed_methods, reason = "R B154")]
    let started = Instant::now();
    let preparation = (|| {
        poll(control)?;
        let mut original = buffer(payload.clauses.len(), control)?;
        for clause in &payload.clauses {
            let mut literals = buffer(clause.len(), control)?;
            literals.extend(
                clause
                    .iter()
                    .map(|literal| Var(literal.variable).lit(!literal.positive)),
            );
            original.push(literals);
        }
        let plan = sat::bve::plan_owned(payload.num_vars as usize, original, frozen, control)
            .map_err(Reason::Stopped)?;
        if plan.steps.is_empty() && plan.live.iter().all(|&live| live) {
            return Ok(None);
        }
        let checked;
        let selected = match search {
            model::Search::Checked => {
                let input = boolean_input(payload, control)?;
                #[cfg(test)]
                let accepted = if fault == BveFault::MissingHint {
                    bve_check::check_with_fault(
                        &input,
                        payload,
                        &plan,
                        frozen,
                        control,
                        bve_check::Fault::MissingHint,
                    )?
                } else {
                    bve_check::check(&input, payload, &plan, frozen, control)?
                };
                #[cfg(not(test))]
                let accepted = bve_check::check(&input, payload, &plan, frozen, control)?;
                checked = accepted;
                checked.plan()
            }
            model::Search::Model => &plan,
        };
        let mut reduced = buffer(selected.live_clauses().count(), control)?;
        for clause in selected.live_clauses() {
            let mut literals = buffer(clause.len(), control)?;
            literals.extend(clause.iter().copied().map(SatLiteral::from));
            reduced.push(literals);
        }
        let mut excluded = buffer(selected.steps.len(), control)?;
        excluded.extend(selected.steps.iter().map(|step| step.pivot));
        #[cfg(test)]
        if fault == BveFault::InvalidExclusion {
            excluded.push(*frozen.first().ok_or_else(rejected)?);
        }
        poll(control)?;
        Ok(Some((plan, reduced, excluded)))
    })();
    #[allow(clippy::disallowed_methods, reason = "R B155")]
    let preparation_ns = started.elapsed().as_nanos();
    #[cfg(test)]
    let fallback = preparation.is_err();
    let (plan, reduced, excluded) = match preparation {
        Ok(Some(pair)) => pair,
        Ok(None) | Err(Reason::Certificate(_) | Reason::Artifact(_) | Reason::Incomplete) => {
            let mut result = search.solve(
                payload.into(),
                frozen,
                control,
                None,
                #[cfg(test)]
                progress,
            );
            result.check_ns += preparation_ns;
            #[cfg(test)]
            {
                result.bve_fallback = fallback;
            }
            return result;
        }
        Err(reason @ Reason::Stopped(_)) => return unknown_terminal(reason, preparation_ns),
    };
    let mut spent_check_ns = preparation_ns;
    let mut spent_search_ns = 0;
    let mut slice = polls;
    let mut result = loop {
        let eliminated_polls = slice;
        #[cfg(test)]
        let eliminated_polls = match fault {
            BveFault::SearchPolls(polls) => polls,
            _ => eliminated_polls,
        };
        let result = search.solve(
            Cnf {
                num_vars: payload.num_vars,
                clauses: crate::certify::bitblast::ClauseView::Rows(&reduced),
                excluded: &excluded,
            },
            frozen,
            control,
            Some(eliminated_polls),
            #[cfg(test)]
            progress,
        );
        if !searches_the_original(&result) {
            break result;
        }
        spent_check_ns += result.check_ns;
        spent_search_ns += result.search_ns;
        // An eliminated CNF refused before its search leaves the original search unsliced.
        let original_polls = result.capped.then(|| next_slice(slice));
        #[cfg(test)]
        let original_polls = match fault {
            BveFault::OriginalPolls(polls) => Some(polls),
            _ => original_polls,
        };
        let mut fallback = search.solve(
            payload.into(),
            frozen,
            control,
            original_polls,
            #[cfg(test)]
            progress,
        );
        if slice_spent(&fallback) {
            spent_check_ns += fallback.check_ns;
            spent_search_ns += fallback.search_ns;
            slice = next_slice(next_slice(slice));
            continue;
        }
        // The original search decides, so the eliminated CNF has no remains to keep.
        drop((plan, reduced, excluded));
        fallback.check_ns += spent_check_ns;
        fallback.search_ns += spent_search_ns;
        #[cfg(test)]
        {
            fallback.bve_fallback = true;
        }
        return fallback;
    };
    result.check_ns += spent_check_ns;
    result.search_ns += spent_search_ns;
    #[cfg(test)]
    {
        result.bve_variables = plan.steps.len();
        result.bve_prefix_checked = matches!(search, model::Search::Checked);
    }
    #[allow(clippy::disallowed_methods, reason = "R B157")]
    if let Outcome::Sat(model) = &mut result.outcome {
        #[allow(clippy::disallowed_methods, reason = "R B156")]
        let started = Instant::now();
        #[cfg(test)]
        let reconstruct = fault != BveFault::SkipReconstruction;
        #[cfg(not(test))]
        let reconstruct = true;
        let lifted = (|| {
            if reconstruct && !plan.reconstruct(model, control).map_err(Reason::Stopped)? {
                return Ok(false);
            }
            for clause in &payload.clauses {
                poll(control)?;
                if !clause.iter().any(|literal| {
                    model
                        .get(literal.variable as usize)
                        .is_some_and(|value| *value == LBool::from_bool(literal.positive))
                }) {
                    return Ok(false);
                }
            }
            poll(control)?;
            Ok(true)
        })();
        match lifted {
            Ok(true) => {}
            Ok(false) => result.outcome = Outcome::Unknown(Reason::Incomplete),
            Err(reason) => result.outcome = Outcome::Unknown(reason),
        }
        result.check_ns += started.elapsed().as_nanos();
    }
    if matches!(result.outcome, Outcome::Sat(_) | Outcome::CheckedUnsat) {
        result.remains = Some((plan, reduced, excluded));
    }
    result
}

/// Searches `payload` under `control`; with `polls`, a search that reaches that many solver
/// polls without an answer ends `Incomplete` and `capped`.
fn solve_cnf(
    payload: Cnf<'_>,
    frozen: &[Var],
    control: &CheckControl,
    polls: Option<u64>,
    #[cfg(test)] fault: Fault,
    #[cfg(test)] progress: fn(&'static str),
) -> TerminalResult {
    #[cfg(test)]
    progress("certificate");
    #[allow(clippy::disallowed_methods, reason = "R B158")]
    let preparation = Instant::now();
    let mut check_ns = 0;
    let mut search_ns = 0;
    #[cfg(test)]
    let mut stats = SolverStats::default();
    let mut search_started = false;
    let mut accepted_unsat = None;
    let polls_left = Cell::new(polls);
    let capped = Cell::new(false);
    #[allow(clippy::disallowed_methods, reason = "R B159; R B163")]
    let result = (|| {
        poll(control)?;
        let input = capture_cnf(payload, control)?;
        #[cfg(test)]
        let foreign = (fault == Fault::ForeignLedger)
            .then(|| capture_cnf(payload, control))
            .transpose()?;
        let mut solver = prepare_cnf_solver(
            &input,
            payload,
            frozen,
            control,
            #[cfg(test)]
            fault,
        )?;
        check_ns = preparation.elapsed().as_nanos();
        let before = solver.certificate.check_ns;
        #[cfg(test)]
        progress("search");
        #[allow(clippy::disallowed_methods, reason = "R B160")]
        let started = Instant::now();
        search_started = true;
        let result = solver.solve(&[], &mut || {
            control.poll().is_err()
                || match polls_left.get() {
                    Some(0) => {
                        capped.set(true);
                        true
                    }
                    Some(left) => {
                        polls_left.set(Some(left - 1));
                        false
                    }
                    None => false,
                }
        });
        #[allow(clippy::disallowed_methods, reason = "R B161")]
        let search_elapsed = started.elapsed().as_nanos();
        let callback_ns = solver.certificate.check_ns - before;
        check_ns += callback_ns;
        search_ns = search_elapsed.saturating_sub(callback_ns);
        #[cfg(test)]
        {
            stats = solver.stats().clone();
        }
        let model = if result == SolveResult::Sat {
            Some(
                (0..payload.num_vars)
                    .map(|variable| solver.model_value(Var(variable).pos()))
                    .collect(),
            )
        } else {
            None
        };
        #[cfg(test)]
        if result != SolveResult::Unknown {
            progress("certificate");
        }
        #[allow(clippy::disallowed_methods, reason = "R B162")]
        let finishing = Instant::now();
        let terminal = result == SolveResult::Unsat;
        #[cfg(test)]
        if terminal && fault == Fault::SkipFinal {
            SKIPPED_UNSAT.set(true);
        }
        #[cfg(test)]
        let terminal = terminal && fault != Fault::SkipFinal;
        if terminal {
            solver.certificate.inner.final_conflict();
        }
        let unknown = solver.unknown_reason();
        let export_snapshot = &input.snapshot;
        #[cfg(test)]
        let export_snapshot = foreign
            .as_ref()
            .map_or(export_snapshot, |input| &input.snapshot);
        let (artifacts, certificate) = solver.into_checked_artifacts(export_snapshot);
        let answer = match (result, unknown, artifacts) {
            (SolveResult::Unknown, Some(SolveUnknown::Certificate(error)), _) => {
                EngineAnswer::CertificateFailure(error)
            }
            (_, _, Err(error)) => EngineAnswer::Rejected(error),
            (SolveResult::Unknown, Some(SolveUnknown::Stopped), _) if capped.get() => {
                EngineAnswer::Incomplete
            }
            (SolveResult::Unsat, _, Ok(artifacts)) => EngineAnswer::Unsat(artifacts),
            (SolveResult::Sat, _, Ok(_)) => EngineAnswer::Incomplete,
            (SolveResult::Unknown, Some(SolveUnknown::Stopped), _) => EngineAnswer::Stopped(
                control
                    .poll()
                    .expect_err("SAT stopped through its bound control"),
            ),
            _ => EngineAnswer::Incomplete,
        };
        let (answer, evidence) = certificate.inner.finish_answer(answer);
        let result = match answer {
            EngineAnswer::CertificateFailure(error) => Err(Reason::Certificate(error)),
            EngineAnswer::Stopped(reason) => Err(Reason::Stopped(reason)),
            EngineAnswer::Rejected(error) => Err(Reason::Artifact(error)),
            EngineAnswer::Unsat(_) if evidence == Some(UnsatEvidenceLevel::Lemma) => {
                let receipt = certificate
                    .inner
                    .checker
                    .accepted_final()
                    .ok_or_else(rejected)?;
                if !receipt.matches(&input.snapshot, UnsatEvidenceLevel::Lemma) {
                    return Err(rejected());
                }
                accepted_unsat = Some(Box::new(AcceptedUnsat {
                    receipt,
                    snapshot: input.snapshot.clone(),
                }));
                Ok(Outcome::CheckedUnsat)
            }
            EngineAnswer::Incomplete if result == SolveResult::Sat => {
                Ok(Outcome::Sat(model.expect("SAT retains its model")))
            }
            _ => Err(Reason::Incomplete),
        };
        check_ns += finishing.elapsed().as_nanos();
        match result {
            Ok(outcome) => {
                poll(control)?;
                Ok(outcome)
            }
            Err(reason) => Err(reason),
        }
    })();
    #[allow(clippy::disallowed_methods, reason = "R B164")]
    if check_ns == 0 {
        check_ns = preparation.elapsed().as_nanos();
    }
    TerminalResult {
        outcome: result.unwrap_or_else(Outcome::Unknown),
        remains: None,
        accepted_unsat,
        check_ns,
        search_ns,
        search_started,
        capped: capped.get(),
        #[cfg(test)]
        decisions: stats.decisions,
        #[cfg(test)]
        conflicts: stats.conflicts,
        #[cfg(test)]
        bve_variables: 0,
        #[cfg(test)]
        bve_prefix_checked: false,
        #[cfg(test)]
        bve_fallback: false,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod receipt_tests {
    use super::*;
    use crate::certify::bitblast::check_bit_blast;
    use crate::query::CheckLimits;

    fn contradiction() -> BitBlast<u32> {
        BitBlast {
            wires: Vec::new(),
            identities: Vec::new(),
            var_of: Vec::new(),
            roots: vec![crate::certify::bitblast::BitRoot::False],
            clauses: vec![Vec::new()].into(),
            num_vars: 0,
        }
    }

    #[test]
    fn terminal_unsat_requires_accepted_empty_clause_receipt() {
        let control = CheckControl::new(&CheckLimits::default());
        let payload = contradiction();
        let accepted = check_bit_blast(&payload).unwrap();
        let mut terminal = solve(&accepted, &payload, &[], Elimination::Run, &control, |_| {});
        assert!(matches!(terminal.outcome, Outcome::CheckedUnsat));
        assert!(terminal.accepted_unsat.as_ref().unwrap().validates());
        terminal.accepted_unsat = None;
        assert!(matches!(
            finish_certified(terminal).outcome,
            CertifiedOutcome::Unknown(Reason::Certificate(_))
        ));
        assert!(matches!(
            solve_certified(&accepted, &payload, &[], Elimination::Run, &control, |_| {}).outcome,
            CertifiedOutcome::Unsat(_)
        ));
    }

    #[test]
    fn terminal_receipt_refuses_foreign_capture_and_missing_final_then_recovers() {
        let control = CheckControl::new(&CheckLimits::default());
        let payload = contradiction();
        let accepted = check_bit_blast(&payload).unwrap();
        let mut terminal = solve(&accepted, &payload, &[], Elimination::Run, &control, |_| {});
        terminal.accepted_unsat.as_mut().unwrap().snapshot =
            boolean_input(&payload, &control).unwrap().snapshot;
        assert!(matches!(
            finish_certified(terminal).outcome,
            CertifiedOutcome::Unknown(Reason::Certificate(_))
        ));
        let missing =
            solve_with_fault(&accepted, &payload, &[], &control, Fault::SkipFinal, |_| {});
        assert!(missing.accepted_unsat.is_none());
        assert!(matches!(
            finish_certified(missing).outcome,
            CertifiedOutcome::Unknown(_)
        ));
        assert!(matches!(
            solve_certified(&accepted, &payload, &[], Elimination::Run, &control, |_| {}).outcome,
            CertifiedOutcome::Unsat(_)
        ));
    }
}
