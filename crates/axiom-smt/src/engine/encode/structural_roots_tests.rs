// Guards the purge property through the production replay plan: after the real second-check
// detach, attach, and purge, `ReplayPlan::build` over the surviving live-consumer census and the
// first check's capture needs a non-empty set of records, and every artifact those needed records
// name — clause-row artifacts, each normalization event's source, each reason and its result,
// each transient link's artifact — stays readable in the post-purge registry. The needed set is
// the plan's own backward closure, not a hand-walked one.

use super::super::replay_plan::ReplayPlan;
use super::super::structural_capture::*;
use super::super::structural_transfer::CaptureCarrier;
use super::*;
use crate::certify::OrbitRuleId;
use crate::engine::hash::FxHashSet;
use crate::engine::sat::certificate::{RootNormalization, RootNormalizationOutcome};
use crate::engine::sat::transport::PurgedRetainedSolver;
use crate::engine::theory::{TheoryHub, UfOnly};
const WITNESS_ROOTS_REWRITES: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(assert true)(assert (and p (or p q)))(assert p)(assert (or r s))(assert (or (not t) p))(check-sat)";
const WITNESS_ITE_PROXY: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(assert (or (and (= a b) p) (and (= a c) q)))(check-sat)";
const WITNESS_IMPLIED_EQU: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= c d) q)))(check-sat)";
const WITNESS_SYMMETRY: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(define-fun n1 () Bool (= x c))(define-fun n2 () Bool (= x a))(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (or n1 (= a a)))(check-sat)";
const WITNESS_EUF: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(assert (= a b))(check-sat)";
const WITNESS_SCOPED_DEF: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(assert (or (not ab) (not bc)))(assert (or ab (not fac)))(check-sat)";

const WITNESS_SIMPLIFY: &str = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(declare-const d Bool)(declare-const e Bool)(declare-const f Bool)(declare-const g Bool)(declare-const h Bool)(declare-const i Bool)(assert (not a))(assert (or a b c))(assert (or a d e))(assert (or a f g))(assert (or f (not f)))(assert (or a h i))(check-sat)";

const LEARN_EUF_UNSAT_ABC: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))";
const LEARN_EUF_UNSAT_FAC: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))";
const LEARN_TRANS_BOOL: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const u Bool)(declare-const v Bool)(declare-const w Bool)(assert (or (not p) q))(assert (or (not p) (not q)))(assert (or p r))(push 1)(assert (or u v w))(check-sat)";
/// The scenario table: one witness per capture family, the learned-clause checks, the scope
/// expiry checks, the assumption checks, and the conjunct-under-pop scope. The
/// root-scope-contradiction and the transitive-EUF scenarios are excluded: their second
/// checks do not resolve against the first check's capture.
#[derive(Clone, Copy)]
struct Scenario {
    label: &'static str,
    script: &'static str,
    next_script: Option<&'static str>,
    answer: SolveResult,
}

fn scenarios() -> [Scenario; 14] {
    [
        Scenario { label: "roots_rewrites", script: WITNESS_ROOTS_REWRITES, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "ite_proxy", script: WITNESS_ITE_PROXY, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "implied_equ", script: WITNESS_IMPLIED_EQU, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "symmetry", script: WITNESS_SYMMETRY, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "euf", script: WITNESS_EUF, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "scoped_def", script: WITNESS_SCOPED_DEF, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "simplify", script: WITNESS_SIMPLIFY, next_script: None, answer: SolveResult::Sat },
        Scenario { label: "euf_unsat_abc", script: LEARN_EUF_UNSAT_ABC, next_script: Some("(check-sat)"), answer: SolveResult::Unsat },
        Scenario { label: "euf_unsat_fac", script: LEARN_EUF_UNSAT_FAC, next_script: Some("(check-sat)"), answer: SolveResult::Unsat },
        Scenario { label: "trans_bool", script: LEARN_TRANS_BOOL, next_script: Some("(pop 1)(check-sat)"), answer: SolveResult::Sat },
        Scenario {
            label: "pop_expires",
            script: "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert p)(assert (or (not p) q))(check-sat)",
            next_script: Some("(pop 1)(assert (or q p))(check-sat)"),
            answer: SolveResult::Sat,
        },
        Scenario {
            label: "push_assert_pop",
            script: "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert p)(assert (or (not p) q))(assert r)(check-sat)",
            next_script: Some("(pop 1)(check-sat)"),
            answer: SolveResult::Sat,
        },
        Scenario {
            label: "assumptions_diff",
            script: "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) q))(assert (or p r))(check-sat-assuming (q))",
            next_script: Some("(check-sat-assuming (r))"),
            answer: SolveResult::Sat,
        },
        Scenario {
            label: "assumptions_none",
            script: "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) q))(assert (or p r))(assert q)(check-sat-assuming (p))",
            next_script: Some("(check-sat)"),
            answer: SolveResult::Sat,
        },
    ]
}

const CONJUNCT_SCOPE: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) r))(push 1)(assert (and p q r))(pop 1)(check-sat)";

fn conjunct_scope() -> Scenario {
    Scenario {
        label: "conjunct_scope",
        script: CONJUNCT_SCOPE,
        next_script: Some("(check-sat)"),
        answer: SolveResult::Sat,
    }
}

fn table() -> Vec<Scenario> {
    let mut table = scenarios().to_vec();
    table.push(conjunct_scope());
    table
}

// ---- The first check: the production pre-search contract ----

enum FirstCheck {
    Searched(SolveResult),
    /// Production would have answered (Incomplete / Unsat / CertificateFailure) without searching.
    NotSearched(&'static str),
}

/// Symmetry breaking, implied equalities, the readiness and admission barriers, the root_unsat
/// early answer, the certificate node binding, the real search, and the post-search admission
/// validation — the exact production sequence between encode and the census.
fn first_check<C: crate::engine::encode::CertificateEmission>(
    encoder: &mut Encoder<'_, C>,
    snapshot: &QuerySnapshot,
) -> FirstCheck {
    encoder.assert_symmetry_breaking();
    if encoder.solver.certificate.failed() {
        return FirstCheck::NotSearched("symmetry_breaking");
    }
    if encoder.assert_implied_equalities().is_err() {
        return FirstCheck::NotSearched("implied_equalities");
    }
    if !encoder.solver.certificate.ready_for_search() {
        return FirstCheck::NotSearched("ready_for_search");
    }
    if encoder
        .solver
        .validate_artifact_admission(snapshot)
        .is_err()
    {
        return FirstCheck::NotSearched("artifact_admission");
    }
    if encoder.candidate.validate_for(&encoder.solver).is_err() {
        return FirstCheck::NotSearched("candidate_validation");
    }
    if encoder.root_unsat {
        return FirstCheck::NotSearched("root_unsat");
    }
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    if encoder
        .solver
        .validate_artifact_admission(snapshot)
        .is_err()
    {
        return FirstCheck::NotSearched("post_search_admission");
    }
    FirstCheck::Searched(answer)
}

// ---- The second check: the real owner moves through the purge ----

#[derive(Debug)]
struct Refusal {
    step: &'static str,
    reason: String,
}

type RetainedEncoder<'a> = Encoder<
    'a,
    CheckingCertificate<
        'a,
        crate::engine::sat::certificate::NoLrat,
        crate::engine::retained::RetainedTables,
    >,
>;

/// The purge read-back through the production replay plan: the first-check facts, the plan's
/// needed records, every artifact those records name with its presence in the post-purge
/// registry, the real simplifying normalizations, and the guarded invariant lines (empty = held).
struct Report {
    answer: SolveResult,
    healthy: bool,
    conflicts: u64,
    reductions: u64,
    /// The production plan built over the real post-purge census; its error when refused.
    plan_ok: bool,
    plan_error: String,
    /// The plan's own needed records — its backward closure, not a hand walk.
    needed: usize,
    /// Every artifact the needed records name, with its presence in the post-purge registry.
    present: Vec<(ArtifactId, bool)>,
    /// The real simplifying normalizations (source, reason artifacts, result).
    real_events: Vec<(ArtifactId, Vec<ArtifactId>, ArtifactId)>,
    clause_premises: Vec<String>,
    local_reasons: Vec<String>,
}

/// The first check's pinned facts: the answer, certificate health, and search stats.
struct First {
    answer: SolveResult,
    healthy: bool,
    conflicts: u64,
    reductions: u64,
}

/// The post-purge read-back: the census on the purged solver, the production replay plan built
/// over it and the first check's capture, and the guarded invariant lines over the capture.
fn read_back(
    mut solver: PurgedRetainedSolver<'_, TheoryHub<UfOnly>, RetainedCheckingCertificate<'_>>,
    next: &QuerySnapshot,
    capture: &CaptureCarrier,
    first: &First,
) -> Result<Report, Refusal> {
    let refusal = |step: &'static str, reason: String| Refusal { step, reason };
    let census = solver
        .checked_occurrences(next)
        .map_err(|e| refusal("census", format!("{e:?}")))?;
    let base = || Report {
        answer: first.answer,
        healthy: first.healthy,
        conflicts: first.conflicts,
        reductions: first.reductions,
        plan_ok: false,
        plan_error: String::new(),
        needed: 0,
        present: Vec::new(),
        real_events: Vec::new(),
        clause_premises: Vec::new(),
        local_reasons: Vec::new(),
    };
    let plan = match ReplayPlan::build(capture, &census) {
        Ok(plan) => plan,
        Err(error) => {
            let mut report = base();
            report.plan_error = format!("{error:?}");
            return Ok(report);
        }
    };
    // The plan's own needed records. Every artifact they name: clause rows, transient links, and
    // (for a normalization whose source is already named) its source, each reason, and its result.
    let graph = capture.graph();
    let needed: FxHashSet<usize> = plan.records.iter().copied().collect();
    let clause_records: FxHashSet<usize> =
        graph.clauses().iter().map(|clause| clause.record).collect();
    let mut named: FxHashSet<ArtifactId> = graph
        .clauses()
        .iter()
        .filter(|clause| needed.contains(&clause.record))
        .map(|clause| clause.artifact)
        .collect();
    for link in graph.links() {
        if needed.contains(&link.record) {
            named.insert(link.artifact);
        }
    }
    let named_before_normalization = named.clone();
    for event in graph.normalizations() {
        if named_before_normalization.contains(&event.source_artifact) {
            named.insert(event.source_artifact);
            for &(_, artifact) in &event.reasons {
                named.insert(artifact);
            }
            if let RootNormalizationOutcome::Simplified(result) = event.outcome {
                named.insert(result);
            }
        }
    }
    let (_, _, registry, _) = census.planning_context();
    let present: Vec<(ArtifactId, bool)> = named
        .iter()
        .map(|&artifact| (artifact, registry.contains(artifact)))
        .collect();
    let normalizations = graph.normalizations();
    let records = graph.introductions();
    // Guard: no record references a clause-emitting record (the premise-through-clause shape).
    let mut clause_premises = Vec::new();
    for (index, record) in records.iter().enumerate() {
        let mut refs = Vec::new();
        references(record, &mut refs);
        for &premise in &refs {
            if premise < records.len() && clause_records.contains(&premise) {
                clause_premises.push(format!(
                    "record[{index}] = {} references clause-emitting record[{premise}] = {}",
                    record_kind(record),
                    record_kind(&records[premise])
                ));
            }
        }
    }
    let mut local_reasons = Vec::new();
    for (index, event) in normalizations.iter().enumerate() {
        for &(_, artifact) in &event.reasons {
            if artifact.is_local() {
                local_reasons.push(format!(
                    "normalization event {index} names the local id as a reason artifact"
                ));
            }
        }
    }
    let real_events: Vec<(ArtifactId, Vec<ArtifactId>, ArtifactId)> = normalizations
        .iter()
        .filter_map(|event| {
            let result = match &event.outcome {
                RootNormalizationOutcome::Simplified(result) => *result,
                _ => return None,
            };
            (!event.reasons.is_empty()
                && (result != event.source_artifact || event.source[..] != event.output[..]))
                .then(|| {
                    (
                        event.source_artifact,
                        event
                            .reasons
                            .iter()
                            .map(|&(_, artifact)| artifact)
                            .collect(),
                        result,
                    )
                })
        })
        .collect();
    Ok(Report {
        answer: first.answer,
        healthy: first.healthy,
        conflicts: first.conflicts,
        reductions: first.reductions,
        plan_ok: true,
        plan_error: String::new(),
        needed: plan.records.len(),
        present,
        real_events,
        clause_premises,
        local_reasons,
    })
}

/// Drive the scenario's first check, run the second check's real preparation (detach, attach,
/// purge) through the owner, and read the post-purge census through the production plan.
fn run_purge_check(
    label: &str,
    script: &str,
    next_script: Option<&str>,
) -> Result<Report, Refusal> {
    let refusal = |step: &'static str, reason: String| Refusal { step, reason };
    let (mut session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let answer = match first_check(&mut encoder, &snapshot) {
        FirstCheck::Searched(answer) => answer,
        FirstCheck::NotSearched(step) => {
            return Err(refusal(
                step,
                "the first check did not complete the production search".to_string(),
            ));
        }
    };
    let stats = encoder.solver.stats();
    let healthy = encoder.solver.certificate.ready_for_search();
    let (conflicts, reductions) = (stats.conflicts, stats.reductions);
    let next = match next_script {
        Some(s) => append_prepared(&mut session, s).0,
        None => snapshot.clone(),
    };
    let true_lit = encoder.engine.0.true_lit;
    let solver = encoder.engine.0.solver;
    let owner: RetainedEngine<RetainedCheckingCertificate<'_>> =
        RetainedEngine::from_solver(solver, true_lit);
    let (mut detached, old_certificate) = owner
        .detach_for_check(&next, &control)
        .map_err(|e| refusal("detach", format!("{e:?}")))?;
    let capture = detached
        .take_structural_capture_for_test()
        .unwrap_or_else(|| panic!("{label}: the first check sealed no replay capture"));
    drop(old_certificate);
    let mut next_certificate =
        RetainedCheckingCertificate::with_level(&next, UnsatEvidenceLevel::Lemma);
    next_certificate.control = Some(&control);
    let attached = detached
        .attach(next_certificate, &next, &control)
        .map_err(|e| refusal("attach", format!("{e:?}")))?;
    let purged = attached
        .purge(&next, &control)
        .map_err(|e| refusal("purge", format!("{e:?}")))?;
    let report = read_back(
        purged.into_solver_for_test(),
        &next,
        &capture,
        &First {
            answer,
            healthy,
            conflicts,
            reductions,
        },
    )?;
    drop(session);
    Ok(report)
}

/// The combined fixture's first check through the retained checking producer: the production
/// barriers, then — after preparation, before the ordinary search — a steered learner that
/// derives [not p] from the Boolean originals, then the ordinary search.
fn combined_first_check(
    encoder: &mut RetainedEncoder<'_>,
    snapshot: &QuerySnapshot,
    dag: &Dag,
) -> SolveResult {
    encoder.assert_symmetry_breaking();
    encoder
        .assert_implied_equalities()
        .expect("diamond must emit implied equalities");
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    encoder.bind_certificate_nodes();
    let or_not_p_q = dag.assertions[6];
    let not_p = dag.args(or_not_p_q)[0];
    let p = dag.args(not_p)[0];
    let activation = encoder.solver.certificate.activation_prefix();
    let p_lit = encoder.lit(p);
    let learned = encoder.solver.learn_decision_for_test(&activation, p_lit);
    assert!(!learned.is_local());
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    encoder.solver.solve(&assumptions, &mut || false)
}

/// The combined fixture through the real second check: the first check on two fresh encoders —
/// the second through the fixture's own owner construction — then the `(pop 1)` purge.
fn run_combined_purge_check() -> Result<Report, Refusal> {
    let refusal = |step: &'static str, reason: String| Refusal { step, reason };
    let (mut session, snapshot, control) =
        prepared_script(super::retained_combined_fixture_tests::COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();

    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let answer = combined_first_check(&mut encoder, &snapshot, &dag);
    let stats = encoder.solver.stats();
    let healthy = encoder.solver.certificate.ready_for_search();
    let (conflicts, reductions) = (stats.conflicts, stats.reductions);

    let owner =
        super::retained_combined_fixture_tests::combined_checked_owner(&snapshot, &control, &dag);
    let next = append_prepared(&mut session, "(pop 1)(check-sat)").0;
    let (mut detached, old_certificate) = owner
        .detach_for_check(&next, &control)
        .map_err(|e| refusal("detach", format!("{e:?}")))?;
    let capture = detached
        .take_structural_capture_for_test()
        .unwrap_or_else(|| panic!("combined: the first check sealed no replay capture"));
    drop(old_certificate);
    let mut next_certificate =
        RetainedCheckingCertificate::with_level(&next, UnsatEvidenceLevel::Lemma);
    next_certificate.control = Some(&control);
    let attached = detached
        .attach(next_certificate, &next, &control)
        .map_err(|e| refusal("attach", format!("{e:?}")))?;
    let purged = attached
        .purge(&next, &control)
        .map_err(|e| refusal("purge", format!("{e:?}")))?;
    let report = read_back(
        purged.into_solver_for_test(),
        &next,
        &capture,
        &First {
            answer,
            healthy,
            conflicts,
            reductions,
        },
    )?;
    drop(session);
    Ok(report)
}

type FullRetainedCertificate<'a> = CheckingCertificate<
    'a,
    crate::engine::sat::certificate::ProofIds,
    crate::engine::retained::RetainedTables,
>;

/// The retained full-certificate producer: plain root clause insertion, so the asserted unit
/// is false at the root before the following clause is added and the normalization events fire.
fn full_producer<'a>(
    snapshot: &'a QuerySnapshot,
    dag: &'a Dag,
) -> Encoder<'a, FullRetainedCertificate<'a>> {
    let certificate = FullRetainedCertificate::with_level(snapshot, UnsatEvidenceLevel::Full);
    Encoder::new_with_certificate(snapshot, dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure))
}

/// The root-simplification scenario through the production FULL retained flow: two checks of
/// the same query on one engine — the first encodes (the asserted unit is false at the root
/// when each following clause is added, so the clauses are simplified against it, the
/// tautology is deleted, and the originals queue for deletion), the second re-searches over
/// the surviving clauses.
fn run_simplification_check() -> Result<SimplificationReport, Refusal> {
    let refusal = |step: &'static str, reason: String| Refusal { step, reason };
    let (session, snapshot, control) = prepared_script(WITNESS_SIMPLIFY);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = full_producer(&snapshot, &dag);
    encoder.encode(&control).unwrap();
    let first = match first_check(&mut encoder, &snapshot) {
        FirstCheck::Searched(answer) => answer,
        FirstCheck::NotSearched(step) => {
            return Err(refusal(
                step,
                "the first check did not complete the production search".to_string(),
            ));
        }
    };
    let healthy = encoder.solver.certificate.ready_for_search();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let second = encoder.solver.solve(&assumptions, &mut || false);
    let capture = &encoder.solver.certificate.structural_capture;
    let report = account_simplification(
        &encoder,
        first,
        second,
        healthy,
        capture.introductions(),
        capture.clauses(),
        capture.normalizations(),
    );
    drop(session);
    Ok(report)
}

/// The scenario's read-back: the real simplification events, the seeds the normalization rule
/// finds through them, the deletions they queue, and the kept closure of the surviving
/// simplified roots over the artifacts the events name.
fn account_simplification(
    encoder: &Encoder<'_, FullRetainedCertificate<'_>>,
    first: SolveResult,
    second: SolveResult,
    healthy: bool,
    records: &[IntroductionRecipe],
    clauses: &[CapturedClause],
    normalizations: &[RootNormalization],
) -> SimplificationReport {
    let deleted_records = records
        .iter()
        .flat_map(|record| match record {
            IntroductionRecipe::Delete { clauses, .. } => clauses
                .iter()
                .map(|&(record, _)| record)
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect::<FxHashSet<usize>>();
    let mut real_results = Vec::new();
    let mut norm_seeds = Vec::new();
    let mut deleted_sources = Vec::new();
    let mut tautologies = 0;
    for event in normalizations {
        match &event.outcome {
            RootNormalizationOutcome::Simplified(result) if *result != event.source_artifact => {
                real_results.push(*result);
                for clause in clauses
                    .iter()
                    .filter(|c| c.artifact == event.source_artifact)
                {
                    if matches!(&records[clause.record], IntroductionRecipe::Root { .. }) {
                        norm_seeds.push(clause.record);
                        if deleted_records.contains(&clause.record) {
                            deleted_sources.push(clause.record);
                        }
                    }
                }
            }
            RootNormalizationOutcome::Tautology => tautologies += 1,
            _ => {}
        }
    }
    let mut kept: FxHashSet<ArtifactId> = FxHashSet::default();
    for &artifact in &real_results {
        kept.extend(encoder.solver.ancestry_for_test(artifact));
    }
    let mut missing = Vec::new();
    for event in normalizations {
        if !matches!(
            &event.outcome,
            RootNormalizationOutcome::Simplified(result) if *result != event.source_artifact
        ) {
            continue;
        }
        let mut named = vec![event.source_artifact];
        for &(_, artifact) in &event.reasons {
            named.push(artifact);
        }
        named.push(match &event.outcome {
            RootNormalizationOutcome::Simplified(result) => *result,
            _ => event.source_artifact,
        });
        for artifact in named {
            if artifact.is_local() || encoder.solver.metadata_for_test(artifact).is_none() {
                continue;
            }
            if !kept.contains(&artifact) {
                missing.push(format!(
                    "simplify: event source {:?} names admitted artifact {:?} outside the kept closure",
                    event.source_artifact, artifact
                ));
            }
        }
    }
    SimplificationReport {
        first,
        second,
        healthy,
        real_results,
        tautologies,
        norm_seeds,
        deleted_sources,
        missing,
    }
}

/// The simplification read-back, owned so it outlives the encoder: the two answers, the
/// certificate health, the real simplification events, and the violation lines (empty = held).
struct SimplificationReport {
    first: SolveResult,
    second: SolveResult,
    healthy: bool,
    real_results: Vec<ArtifactId>,
    tautologies: usize,
    norm_seeds: Vec<usize>,
    deleted_sources: Vec<usize>,
    missing: Vec<String>,
}

// ---- The closure: record-to-record references, exhaustive over IntroductionRecipe ----

fn derived(term: &CapturedTerm, out: &mut Vec<usize>) {
    if let CapturedTerm::Derived(index) = term {
        out.push(*index);
    }
}

fn literal_ref(literal: &CapturedLiteral, out: &mut Vec<usize>) {
    if let CapturedAtom::Term(term) = &literal.atom {
        derived(term, out);
    }
}

fn uf_term(term: &CapturedUfTerm, out: &mut Vec<usize>) {
    if let CapturedUfTerm::Term(captured) = term {
        derived(captured, out);
    }
}

fn uf_node(node: &CapturedUfNode, out: &mut Vec<usize>) {
    match node {
        CapturedUfNode::Term(term) => derived(term, out),
        CapturedUfNode::Bool(_) => {}
        CapturedUfNode::Equality([left, right]) => {
            uf_term(left, out);
            uf_term(right, out);
        }
    }
}

fn uf_step(step: &CapturedUfStep, out: &mut Vec<usize>) {
    match step {
        CapturedUfStep::Congruence { left, right, .. } => {
            uf_node(left, out);
            uf_node(right, out);
        }
        CapturedUfStep::EqualityTrue { node }
        | CapturedUfStep::EqualityFalse { node }
        | CapturedUfStep::EqualityArguments { node } => uf_node(node, out),
    }
}

/// Every record index a record references: its explicit premise/scope/index fields, and every
/// `CapturedTerm::Derived(index)` anywhere inside it, clause literals included.
fn references(recipe: &IntroductionRecipe, out: &mut Vec<usize>) {
    match recipe {
        IntroductionRecipe::Root { .. } => {}
        IntroductionRecipe::OriginalRoot { term, .. } => derived(term, out),
        IntroductionRecipe::Rewrite {
            from,
            to,
            premises,
            scope,
            ..
        } => {
            derived(from, out);
            derived(to, out);
            out.extend(premises.iter().copied());
            out.push(*scope);
        }
        IntroductionRecipe::Conjunct { premise, term, .. } => {
            out.push(*premise);
            derived(term, out);
        }
        IntroductionRecipe::TermIte { term, scope, .. } => {
            derived(term, out);
            out.push(*scope);
        }
        IntroductionRecipe::Proxy { term, scope, .. } => {
            derived(term, out);
            out.push(*scope);
        }
        IntroductionRecipe::ImpliedEquality { scope, .. } => out.push(*scope),
        IntroductionRecipe::Orbit(orbit) => {
            orbit.members.iter().for_each(|t| derived(t, out));
            orbit.transposition.iter().for_each(|t| derived(t, out));
            orbit.cycle.iter().for_each(|t| derived(t, out));
            derived(&orbit.candidate, out);
            derived(&orbit.fresh, out);
            out.push(orbit.range_premise);
            orbit.clause.iter().for_each(|l| literal_ref(l, out));
        }
        IntroductionRecipe::Theory(theory) => {
            theory.literals.iter().for_each(|n| uf_node(n, out));
            theory.steps.iter().for_each(|s| uf_step(s, out));
            theory.clause.iter().for_each(|l| literal_ref(l, out));
            if let Some(scope) = theory.scope.as_ref() {
                out.push(*scope);
            }
        }
        IntroductionRecipe::TrustedLearned { clause, scope } => {
            clause.iter().for_each(|l| literal_ref(l, out));
            if let Some(scope) = scope.as_ref() {
                out.push(*scope);
            }
        }
        IntroductionRecipe::Delete { clauses } => {
            for &(record, _) in clauses.iter() {
                out.push(record);
            }
        }
        IntroductionRecipe::Final { premise, .. } => out.push(*premise),
        IntroductionRecipe::Scope { assumptions, .. } => {
            for assumption in assumptions.iter() {
                derived(&assumption.term, out);
                derived(&assumption.atom, out);
            }
        }
        IntroductionRecipe::Definition {
            term,
            auxiliaries,
            scope,
            ..
        } => {
            derived(term, out);
            auxiliaries.iter().for_each(|(_, t)| derived(t, out));
            out.push(*scope);
        }
        IntroductionRecipe::DefaultEncoding {
            term,
            auxiliaries,
            scope,
            ..
        } => {
            derived(term, out);
            auxiliaries.iter().for_each(|(_, t)| derived(t, out));
            out.push(*scope);
        }
        IntroductionRecipe::Term { arguments, .. } => {
            arguments.iter().for_each(|t| derived(t, out))
        }
        IntroductionRecipe::Atom { term, .. } => derived(term, out),
        IntroductionRecipe::EqualityAtom { left, right, .. } => {
            derived(left, out);
            derived(right, out);
        }
        IntroductionRecipe::Alias { term, .. } => derived(term, out),
        IntroductionRecipe::EqualityAlias { left, right, .. } => {
            derived(left, out);
            derived(right, out);
        }
        IntroductionRecipe::ReflexiveEquality { left, right, .. } => {
            derived(left, out);
            derived(right, out);
        }
    }
}

/// Needed = the backward closure, over record-to-record references, of the seed records (records
/// name only earlier records, so this is acyclic).
fn backward_closure(seeds: &[usize], records: &[IntroductionRecipe]) -> FxHashSet<usize> {
    let mut needed: FxHashSet<usize> = seeds.iter().copied().collect();
    let mut stack: Vec<usize> = seeds
        .iter()
        .copied()
        .filter(|&record| record < records.len())
        .collect();
    while let Some(record) = stack.pop() {
        if record >= records.len() {
            continue;
        }
        let mut refs = Vec::new();
        references(&records[record], &mut refs);
        for reference in refs {
            if reference < records.len() && needed.insert(reference) {
                stack.push(reference);
            }
        }
    }
    needed
}

fn record_kind(record: &IntroductionRecipe) -> &'static str {
    match record {
        IntroductionRecipe::Root { .. } => "Root",
        IntroductionRecipe::OriginalRoot { .. } => "OriginalRoot",
        IntroductionRecipe::Rewrite { .. } => "Rewrite",
        IntroductionRecipe::Conjunct { .. } => "Conjunct",
        IntroductionRecipe::TermIte { .. } => "TermIte",
        IntroductionRecipe::Proxy { .. } => "Proxy",
        IntroductionRecipe::ImpliedEquality { .. } => "ImpliedEquality",
        IntroductionRecipe::Orbit(..) => "Orbit",
        IntroductionRecipe::Theory(..) => "Theory",
        IntroductionRecipe::TrustedLearned { .. } => "TrustedLearned",
        IntroductionRecipe::Delete { .. } => "Delete",
        IntroductionRecipe::Final { .. } => "Final",
        IntroductionRecipe::Scope { .. } => "Scope",
        IntroductionRecipe::Definition { .. } => "Definition",
        IntroductionRecipe::DefaultEncoding { .. } => "DefaultEncoding",
        IntroductionRecipe::Term { .. } => "Term",
        IntroductionRecipe::Atom { .. } => "Atom",
        IntroductionRecipe::EqualityAtom { .. } => "EqualityAtom",
        IntroductionRecipe::Alias { .. } => "Alias",
        IntroductionRecipe::EqualityAlias { .. } => "EqualityAlias",
        IntroductionRecipe::ReflexiveEquality { .. } => "ReflexiveEquality",
    }
}

// ---- The checks, per scenario ----

fn check_scenario(label: &str, report: &Report, answer: SolveResult) {
    assert_eq!(
        report.answer, answer,
        "{label}: first check answered {answer:?}"
    );
    assert!(
        report.healthy,
        "{label}: certificate not ready for search after the first check"
    );
    assert!(
        report.clause_premises.is_empty(),
        "{label}: {}",
        report.clause_premises.join("; ")
    );
    assert!(
        report.local_reasons.is_empty(),
        "{label}: {}",
        report.local_reasons.join("; ")
    );
    assert!(
        report.plan_ok,
        "{label}: the production replay plan was refused: {}",
        report.plan_error
    );
    assert!(
        report.needed >= 1,
        "{label}: the production plan needs no record"
    );
    assert!(
        report.present.iter().all(|(_, present)| *present),
        "{label}: {}",
        report
            .present
            .iter()
            .filter(|(_, present)| !*present)
            .map(|(artifact, _)| format!(
                "the needed record's artifact is gone after the purge: {artifact:?}"
            ))
            .collect::<Vec<_>>()
            .join("; ")
    );
}

// ---- The tests ----

#[test]
fn needed_record_artifacts_survive_the_purge() {
    for scenario in table() {
        let report = run_purge_check(scenario.label, scenario.script, scenario.next_script)
            .unwrap_or_else(|refusal| {
                panic!(
                    "{} refused at {}: {}",
                    scenario.label, refusal.step, refusal.reason
                )
            });
        check_scenario(scenario.label, &report, scenario.answer);
    }
}

/// A real simplifying root normalization: the source asserts the query's own true literal
/// negated, false at the root, so the clause simplifies against the recorded unit reason
/// before the second check's detach, attach, and purge. The scope is popped before the second
/// check, so the surviving needed record names the unit the normalization cites as its reason,
/// which must stay inside the post-purge registry.
#[test]
fn real_normalization_survives_the_purge() {
    let report = run_purge_check(
        "real_scope_pop",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p (not true) q))(check-sat)",
        Some("(pop 1)(assert (or q p))(check-sat)"),
    )
    .unwrap_or_else(|refusal| panic!("real_scope_pop refused at {}: {}", refusal.step, refusal.reason));
    check_scenario("real_scope_pop", &report, SolveResult::Sat);
    assert!(
        !report.real_events.is_empty(),
        "real_scope_pop: no real simplifying normalization"
    );
    let named = |artifact: &ArtifactId| report.present.iter().any(|(a, _)| a == artifact);
    for (_, reasons, _) in &report.real_events {
        for reason in reasons {
            assert!(
                named(reason),
                "real_scope_pop: no needed record names the normalization reason {reason:?}"
            );
        }
    }
    for (artifact, present) in &report.present {
        assert!(
            *present,
            "real_scope_pop: named artifact {artifact:?} is gone from the post-purge registry"
        );
    }
    assert!(
        !report.present.is_empty(),
        "real_scope_pop: the retirement read-back measured no named artifact"
    );
}

/// The simplification scenario's non-vacuity: a real simplification fires, a seed resolves
/// through it, the originals queue for deletion, and the event's named artifacts stay kept.
#[test]
fn root_simplification_is_recorded_and_kept() {
    let report = run_simplification_check().unwrap_or_else(|refusal| {
        panic!(
            "simplification refused at {}: {}",
            refusal.step, refusal.reason
        )
    });
    assert_eq!(
        report.first,
        SolveResult::Sat,
        "simplification: first check answer"
    );
    assert_eq!(
        report.second,
        SolveResult::Sat,
        "simplification: second check answer"
    );
    assert!(report.healthy, "simplification: certificate unhealthy");
    assert!(
        !report.real_results.is_empty(),
        "simplification: no normalization event has a result different from its source"
    );
    assert!(
        report.tautologies >= 1,
        "simplification: the tautology assert is not deleted"
    );
    assert!(
        !report.norm_seeds.is_empty(),
        "simplification: no seed found through a simplifying normalization"
    );
    assert!(
        !report.deleted_sources.is_empty(),
        "simplification: no simplified original is queued for deletion"
    );
    assert!(
        report.missing.is_empty(),
        "simplification: {}",
        report.missing.join("; ")
    );
}

/// The combined fixture's second check through its owner construction: the learned clause,
/// the pop, and the purge.
#[test]
fn combined_fixture_record_artifacts_survive_the_purge() {
    let report = run_combined_purge_check().unwrap_or_else(|refusal| {
        panic!("combined refused at {}: {}", refusal.step, refusal.reason)
    });
    check_scenario("combined", &report, SolveResult::Sat);
    assert!(
        report.clause_premises.is_empty(),
        "combined: {}",
        report.clause_premises.join("; ")
    );
    assert!(
        report.local_reasons.is_empty(),
        "combined: {}",
        report.local_reasons.join("; ")
    );
}

#[test]
fn no_record_premises_on_a_clause_emitting_record() {
    // If this ever fails, a needed record can premise on a clause-emitting record whose clause
    // artifact expires while the referencing record survives: the kept closure must then also
    // retain the premise's clause artifact.
    for scenario in table() {
        let report = run_purge_check(scenario.label, scenario.script, scenario.next_script)
            .unwrap_or_else(|refusal| {
                panic!(
                    "{} refused at {}: {}",
                    scenario.label, refusal.step, refusal.reason
                )
            });
        assert!(
            report.clause_premises.is_empty(),
            "{}: {}",
            scenario.label,
            report.clause_premises.join("; ")
        );
    }
}

#[test]
fn normalization_reasons_name_no_local_artifact() {
    // If this ever fails, the intrinsic local id reaches the kept closure as a normalization
    // reason: the closure walk must then treat the local id as a census root.
    for scenario in table() {
        let report = run_purge_check(scenario.label, scenario.script, scenario.next_script)
            .unwrap_or_else(|refusal| {
                panic!(
                    "{} refused at {}: {}",
                    scenario.label, refusal.step, refusal.reason
                )
            });
        assert!(
            report.local_reasons.is_empty(),
            "{}: {}",
            scenario.label,
            report.local_reasons.join("; ")
        );
    }
}

/// The 3-SAT core the reducer must delete from: an escape-variable pigeonhole over declared
/// Bool constants — H+1 pigeons, H holes, plus a fresh `esc`. With `esc` false the exclusivity is
/// the unsat core the first check's search refutes; with it true the extra pigeon escapes, so the
/// instance is satisfiable. `extra` asserts one more pigeon placement for the second check.
fn escape_pigeonhole_script(holes: u32) -> (String, String) {
    let pigeons = holes + 1;
    let var = |p: u32, h: u32| format!("x{p}_{h}");
    let mut decls = String::from("(set-logic QF_UF)");
    for p in 0..pigeons {
        for h in 0..holes {
            decls.push_str(&format!("(declare-const {} Bool)", var(p, h)));
        }
    }
    decls.push_str("(declare-const esc Bool)");
    let mut asserts = String::new();
    for p in 0..pigeons {
        let lits: Vec<String> = (0..holes).map(|h| var(p, h)).collect();
        if p == holes {
            asserts.push_str(&format!("(assert (or {} esc))", lits.join(" ")));
        } else {
            asserts.push_str(&format!("(assert (or {}))", lits.join(" ")));
        }
    }
    for h in 0..holes {
        for p in 0..pigeons {
            for q in (p + 1)..pigeons {
                asserts.push_str(&format!(
                    "(assert (or (not {}) (not {}) esc))",
                    var(p, h),
                    var(q, h)
                ));
            }
        }
    }
    asserts.push_str(&format!("(assert {})", var(0, 0)));
    let script = format!("{decls}{asserts}(check-sat)");
    let extra = format!("(assert {})(check-sat)", var(1, 1));
    (script, extra)
}

#[ignore = "slow reduction scenario (minutes in the debug build); run with --ignored"]
#[test]
fn reduction_check_keeps_needed_record_artifacts() {
    let (script, extra) = escape_pigeonhole_script(14);
    let report = run_purge_check("reduction", &script, Some(&extra)).unwrap_or_else(|refusal| {
        panic!(
            "reduction scenario refused at {}: {}",
            refusal.step, refusal.reason
        )
    });
    check_scenario("reduction", &report, SolveResult::Sat);
    assert!(
        report.reductions > 0,
        "reduction scenario: the reducer never ran (reductions={})",
        report.reductions
    );
    assert!(
        report.conflicts > 1_000,
        "reduction scenario: search passed no reduction threshold (conflicts={})",
        report.conflicts
    );
}

#[test]
fn backward_closure_follows_orbit_and_theory_clause_literals() {
    // The clause literals of an Orbit and a Theory record are the only fields that reach the
    // derived records below them: without them, the needed set loses the literal's premise.
    let literal = CapturedLiteral {
        atom: CapturedAtom::Term(CapturedTerm::Derived(0)),
        positive: true,
    };
    let records = vec![
        IntroductionRecipe::Alias {
            term: CapturedTerm::Derived(usize::MAX),
            literal: Lit(0),
        },
        IntroductionRecipe::Orbit(Box::new(CapturedOrbit {
            rule: OrbitRuleId::QF_UF_ORBIT_RESTRICTION_V1,
            block: 0,
            position: 0,
            members: Vec::new().into_boxed_slice(),
            transposition: Vec::new().into_boxed_slice(),
            cycle: Vec::new().into_boxed_slice(),
            range_premise: usize::MAX,
            candidate: CapturedTerm::Derived(usize::MAX),
            fresh: CapturedTerm::Derived(usize::MAX),
            clause: vec![literal].into_boxed_slice(),
        })),
        IntroductionRecipe::Theory(Box::new(CapturedTheory {
            clause: vec![literal].into_boxed_slice(),
            literals: Vec::new().into_boxed_slice(),
            steps: Vec::new().into_boxed_slice(),
            scope: None,
        })),
    ];
    let orbit_needed = backward_closure(&[1], &records);
    assert!(
        orbit_needed.contains(&0),
        "Orbit.clause literals must reach their derived records: {orbit_needed:?}"
    );
    let theory_needed = backward_closure(&[2], &records);
    assert!(
        theory_needed.contains(&0),
        "Theory.clause literals must reach their derived records: {theory_needed:?}"
    );
}
