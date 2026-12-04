// C2F combined fixture: the retained plan's substrate for the replay
// acceptance tests (T1/T4). One supported formula carrying every producer
// population the plan names:
//
//   * range-and-distinct symmetry: `(distinct a b c)` + `(or (= x a) (= x b) (= x c))`;
//   * diamond-to-congruence: `(or (and (= d y) (= y e)) (and (= d z) (= z e)))`
//     plus two equalities that share `f(d)`/`f(e)`;
//   * a compatible Boolean learner: `(or (not p) q)`, `(or (not p) r)`,
//     `(or (not q) (not r))` — a conflict over `p` derives unit [not p];
//   * the real originals in an ancestor scope (all assertions in `(push 1)`),
//     so the learner's clauses carry root-and-ancestor guards and long
//     physical storage;
//   * an unrelated deeper child scope holding `w`, the pop target of check 2.
//
// This module only characterizes what today's tree holds; it replays nothing
// and adds no production code beyond the `#[cfg(test)]` accessors named in
// the report:
//   Part A (`combined_checked_owner`): the first real check through the
//         retained CHECKING producer — encode, a steered learner before
//         the ordinary search, then the SAT answer;
//   Part B (`combined_fixture_populations_after_first_check`): asserts and
//         prints each population of the solver storage and the captured
//         graph;
//   Part C (`combined_second_check_*`): the second check as far as today's
//         tree goes, driven through the existing transport with a fresh
//         checking certificate.
use super::*;
use crate::engine::encode::structural_capture::{CapturedUfStep, IntroductionRecipe};
use crate::engine::encode::structural_transfer::RecordCounts;
use crate::engine::retained::RetainedTables;
use crate::engine::sat::certificate::RootNormalizationOutcome;
use crate::engine::sat::retained::CheckedOccurrenceSource;

pub(super) const COMBINED_FIRST: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)",
    "(define-fun n1 () Bool (= x c))",
    "(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const y V)(declare-const z V)",
    "(declare-fun f (V) V)",
    "(declare-const t Bool)(declare-const u Bool)(declare-const w Bool)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)",
    "(push 1)",
    "(assert (distinct a b c))",
    "(assert (or (= x a) (= x b) (= x c)))",
    "(assert (or n1 (= a a)))",
    "(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))",
    "(assert (or (not (= (f d) (f e))) t u))",
    "(assert (or (not (= (f d) (f e))) (not t) u))",
    "(assert (or (not p) q))",
    "(assert (or (not p) r))",
    "(assert (or (not q) (not r)))",
    "(push 1)",
    "(assert w)",
    "(check-sat)",
);

const COMBINED_POP_CHILD: &str = "(pop 1)(check-sat)";
const COMBINED_ASSUME_P: &str = "(pop 1)(check-sat-assuming (p))";

/// Part A: run the first real check with the retained checking producer.
/// Encode, then — after the preparation barriers, before the ordinary
/// search — steer the learner with a root-and-ancestor conflict so the
/// owned storage holds a learned [not p] clause, then search and answer
/// SAT. The model is verified independently by the populations test.
pub(super) fn combined_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    // Steering target: `p` from `(or (not p) q)` — assertion index 6.
    let or_not_p_q = dag.assertions[6];
    assert_eq!(dag.node(or_not_p_q).operator, Operator::Or);
    let not_p = dag.args(or_not_p_q)[0];
    assert_eq!(dag.node(not_p).operator, Operator::Not);
    let p = dag.args(not_p)[0];

    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(
        encoder.assert_symmetry_breaking() > 0,
        "range-and-distinct orbit must emit symmetry clauses"
    );
    assert!(
        encoder.assert_implied_equalities().unwrap() > 0,
        "diamond must emit implied equalities"
    );
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    encoder.bind_certificate_nodes();

    // Plan steering point 2: decide `p` under the root-and-ancestor scope
    // selectors only (no deeper-child, query, user-assumption, or pass
    // ancestry), run real propagation and on_conflict, and derive [not p]
    // from exactly the three Boolean originals. The steer backtracks to
    // level 0; the ordinary search below restores the full ordered
    // activation.
    let activation = encoder.engine.solver.certificate.activation_prefix();
    let p_lit = encoder.lit(p);
    let learned = encoder.solver.learn_decision_for_test(&activation, p_lit);
    assert!(!learned.is_local());
    let ancestry = encoder.solver.ancestry_for_test(learned);
    let metadata = encoder
        .solver
        .metadata_for_test(learned)
        .expect("steered learner has metadata");
    assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
    let provenance = metadata.provenance().as_slice();
    for index in [6usize, 7, 8] {
        assert!(
            provenance.contains(&snapshot.assertions()[index].id),
            "learned clause provenance misses Boolean original {index}: {provenance:?}"
        );
    }
    assert!(
        !provenance.contains(&snapshot.assertions()[9].id),
        "learned clause carries the deeper-child w original: {provenance:?}"
    );
    eprintln!(
        "C2F steered learner: lit={learned:?} ancestry={ancestry:?} provenance={provenance:?}"
    );

    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(matches!(answer, SolveResult::Sat));

    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    RetainedEngine::from_solver(solver, true_lit)
}

#[test]
fn combined_fixture_populations_after_first_check() {
    let (session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = combined_checked_owner(&snapshot, &control, &dag);

    // The fixture is supported: an independently fresh (disabled) check
    // decides SAT and its reconstructed model independently evaluates
    // every exact original true.
    let fresh = solve(&snapshot, &control, &mut EngineStats::default());
    match fresh {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(&snapshot, candidate);
        }
        _ => panic!("C2F fixture is not supported"),
    }

    let solver = &owner.solver;
    let capture = &owner.solver.certificate.structural_capture;

    // --- Solver storage populations (surviving storage after check 1). ---
    let consumers = solver.consumers_for_test();
    let mut units = 0;
    let mut binaries = 0;
    let mut long = 0;
    let mut learned = 0;
    for consumer in &consumers {
        match consumer.location.0 {
            "unit" => units += 1,
            "binary" => binaries += 1,
            "original" | "learned" | "explanation" => {
                if consumer.lits.len() >= 3 {
                    long += 1;
                }
                if consumer.location.0 == "learned" {
                    learned += 1;
                }
            }
            _ => {}
        }
    }
    let (deleted_originals, deleted_learnts, deleted_explanations) =
        solver.deleted_clauses_for_test();
    let root_reasons = solver.root_reason_kinds_for_test();
    let mut root_reason_kinds = std::collections::BTreeMap::new();
    for (kind, _) in &root_reasons {
        *root_reason_kinds.entry(*kind).or_insert(0) += 1;
    }

    assert!(units > 0, "surviving units");
    assert!(binaries > 0, "surviving binaries");
    assert!(long > 0, "surviving long clauses");
    assert!(learned > 0, "steered learner clause");
    assert!(!root_reasons.is_empty(), "root (level-0) reasons");
    // Characterized, not asserted: this run's search/reducer deletes no
    // clauses — the reducer runs only after REDUCE_INIT conflicts
    // (sat/reduce.rs) and this short SAT search reaches none; no
    // subsumption deletion occurs either. The plan's obligation 5 (steered
    // `delete_clause` of the first two Boolean antecedent longs +
    // `collect_garbage`) is what populates deleted sources; that is a
    // test-hook deletion, not search/reducer deletion.
    eprintln!(
        "C2F storage: units={} binaries={} long={} learned={} \
         deleted(originals,learnts,explanations)=({},{},{}) \
         root_reasons={} kinds={:?}",
        units,
        binaries,
        long,
        learned,
        deleted_originals,
        deleted_learnts,
        deleted_explanations,
        root_reasons.len(),
        root_reason_kinds
    );

    // --- Pass populations. The checking path records each pass clause
    //     into the capture with its source (`before_clause` ->
    //     `record_clause`); the retained-driver `pass_emissions`
    //     thread-local is only populated by the non-checking driver, so
    //     the capture is the observation point here. ---
    let symmetry = capture
        .clauses()
        .iter()
        .filter(|clause| clause.source == ClauseSource::Symmetry)
        .count();
    let equality = capture
        .clauses()
        .iter()
        .filter(|clause| clause.source == ClauseSource::EqualityLearning)
        .count();
    assert!(symmetry > 0, "symmetry clauses captured with their source");
    assert!(
        equality > 0,
        "implied-equality clauses captured with their source"
    );
    eprintln!("C2F pass clauses (captured): symmetry={symmetry} equality={equality}");

    // --- Captured graph populations (the certificate's capture). ---
    let mut introduction_counts = std::collections::BTreeMap::new();
    for recipe in capture.introductions() {
        let name = match recipe {
            IntroductionRecipe::Root { .. } => "Root",
            IntroductionRecipe::OriginalRoot { .. } => "OriginalRoot",
            IntroductionRecipe::Rewrite { .. } => "Rewrite",
            IntroductionRecipe::Conjunct { .. } => "Conjunct",
            IntroductionRecipe::TermIte { .. } => "TermIte",
            IntroductionRecipe::Proxy { .. } => "Proxy",
            IntroductionRecipe::ImpliedEquality { .. } => "ImpliedEquality",
            IntroductionRecipe::Orbit(_) => "Orbit",
            IntroductionRecipe::Theory(_) => "Theory",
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
        };
        *introduction_counts.entry(name).or_insert(0) += 1;
    }
    let roots = introduction_counts.get("Root").copied().unwrap_or(0);
    let original_roots = introduction_counts
        .get("OriginalRoot")
        .copied()
        .unwrap_or(0);
    let lowered_conjunct_roots = capture
        .introductions()
        .iter()
        .filter(|recipe| {
            matches!(recipe, IntroductionRecipe::Root { lowered: true, clauses, .. } if !clauses.is_empty())
        })
        .count();
    let definitions = introduction_counts.get("Definition").copied().unwrap_or(0)
        + introduction_counts
            .get("DefaultEncoding")
            .copied()
            .unwrap_or(0);
    let proxies = introduction_counts.get("Proxy").copied().unwrap_or(0);
    let term_ites = introduction_counts.get("TermIte").copied().unwrap_or(0);
    assert!(roots > 0, "original roots");
    assert!(original_roots > 0, "original root records");
    assert!(
        lowered_conjunct_roots > 0,
        "lowered root carrying its conjunct clauses"
    );
    assert!(definitions > 0, "definition records");

    let mut orbit_blocks =
        std::collections::BTreeMap::<usize, std::collections::BTreeSet<u32>>::new();
    let mut orbit_widest_members = 0usize;
    let mut theory_lemmas = 0;
    let mut congruence_lemmas = 0;
    let mut scopes = 0;
    let mut scoped = 0;
    for recipe in capture.introductions() {
        match recipe {
            // One capture record per symmetry clause; each record carries the
            // whole orbit block (its members are the block's positions).
            IntroductionRecipe::Orbit(orbit) => {
                orbit_widest_members = orbit_widest_members.max(orbit.members.len());
                orbit_blocks
                    .entry(orbit.block)
                    .or_default()
                    .insert(orbit.position);
            }
            IntroductionRecipe::Theory(theory) => {
                theory_lemmas += 1;
                if theory
                    .steps
                    .iter()
                    .any(|step| matches!(step, CapturedUfStep::Congruence { .. }))
                {
                    congruence_lemmas += 1;
                }
            }
            IntroductionRecipe::Scope { assumptions, .. } => {
                scopes += 1;
                if !assumptions.is_empty() {
                    scoped += 1;
                }
            }
            _ => {}
        }
    }
    assert!(!orbit_blocks.is_empty(), "orbit block captured");
    assert!(
        orbit_widest_members > 1,
        "orbit block with more than one position (member)"
    );
    // Characterized, not asserted: this run's ordinary search finds the
    // model without explaining any theory-derived literal, so the capture
    // holds no Theory introductions (theory_lemmas=0, congruence_lemmas=0).
    // The plan's obligation 3 — a steered `explain_var(G, true)` at the real
    // assignment of G = `(f d = f e)` — is what populates the ordered-EUF
    // theory lemma with a congruence step; it needs a mid-search test hook
    // the current tree does not have (C2F adds no behavioral hooks).
    assert!(scopes > 0, "captured scope records");
    // Characterized, not asserted: no captured scope carries assumptions
    // (scoped=0). `CheckingCertificate::scope` records a scope's assumptions
    // only when the artifact's metadata is `ValidityContext::SingleQuery`
    // (`ArtifactMeta::single_query_key`); every scope()-calling
    // producer in this run — local_truth, rewrite, default_definition,
    // term_ite, proxy_alias, implied_equality — ran with Local/Scoped
    // validity, so each Scope introduction's assumptions list is empty.
    // What populates it: a SingleQuery-valid (assumption-dependent,
    // query-keyed) artifact through one of those producers — the plan's
    // point-3 query-guarded equality E or its SingleQuery companion arm.
    eprintln!(
        "C2F capture introductions: {:?} orbit_blocks={:?} \
         orbit_widest_members={} lowered_conjunct_roots={} theory_lemmas={} \
         congruence_lemmas={} scopes={} scoped={} proxies={} term_ites={}",
        introduction_counts,
        orbit_blocks,
        orbit_widest_members,
        lowered_conjunct_roots,
        theory_lemmas,
        congruence_lemmas,
        scopes,
        scoped,
        proxies,
        term_ites
    );

    let mut clause_sources = std::collections::BTreeMap::new();
    for clause in capture.clauses() {
        *clause_sources
            .entry(format!("{:?}", clause.source))
            .or_insert(0) += 1;
    }
    let mut normalization_outcomes = std::collections::BTreeMap::new();
    for normalization in capture.normalizations() {
        let name = match normalization.outcome {
            RootNormalizationOutcome::Simplified(_) => "Simplified",
            RootNormalizationOutcome::Tautology => "Tautology",
            RootNormalizationOutcome::Satisfied(_) => "Satisfied",
        };
        *normalization_outcomes.entry(name).or_insert(0) += 1;
    }
    assert!(
        !normalization_outcomes.is_empty(),
        "at least one root normalization"
    );
    eprintln!(
        "C2F capture: clauses={:?} metadata={} artifacts={} normalizations={:?}",
        clause_sources,
        capture.metadata().len(),
        capture.artifacts().len(),
        normalization_outcomes
    );
    let _ = session;
}

struct SecondCheckReport {
    first_counts: RecordCounts,
    carrier_after_detach: RecordCounts,
    carrier_after_attach: RecordCounts,
    carrier_after_purge: RecordCounts,
    new_capture_empty: bool,
    scheduled_variables: usize,
    census_records: usize,
    census_units: usize,
    census_binaries: usize,
    census_long: usize,
    census_reasons: usize,
    census_administrative: usize,
    approved: usize,
    approve_error: Option<String>,
    seal_error: Option<String>,
    retired: bool,
    retire_error: Option<String>,
    activation: Option<Vec<Lit>>,
    retired_consumers: Option<Vec<String>>,
}

/// Part C: drive the second check through the existing transport with a
/// fresh checking certificate, as far as today's tree goes. Every step that
/// refuses is recorded with its exact error; the variant stops there.
fn combined_second_check(
    owner: RetainedEngine<RetainedCheckingCertificate<'_>>,
    snapshot2: &QuerySnapshot,
    control: &CheckControl,
) -> SecondCheckReport {
    let first_counts = owner.solver.certificate.structural_capture.record_counts();

    let (detached, old_certificate) = owner
        .detach_for_check(snapshot2, control)
        .expect("detach_for_check accepts the checking certificate");
    drop(old_certificate);
    let carrier_after_detach = *detached
        .structural_capture()
        .expect("capture sealed into the carrier")
        .counts();
    assert_eq!(
        carrier_after_detach, first_counts,
        "carrier record counts equal the first check's capture"
    );

    let mut next = RetainedCheckingCertificate::with_level(snapshot2, UnsatEvidenceLevel::Lemma);
    next.control = Some(control);
    let mut attached = detached
        .attach(next, snapshot2, control)
        .expect("attach accepts the fresh checking certificate");
    let new_capture_empty = {
        let solver = attached.solver_for_test();
        let counts = solver.certificate().structural_capture.record_counts();
        counts
            == RecordCounts {
                introductions: 0,
                clauses: 0,
                metadata: 0,
                links: 0,
                local_context: None,
                artifacts: 0,
                normalizations: 0,
            }
    };
    let carrier_after_attach = *attached
        .structural_capture()
        .expect("carrier survives attach")
        .counts();

    let mut purged = attached
        .purge(snapshot2, control)
        .expect("purge accepts the checking certificate");
    let carrier_after_purge = *purged
        .structural_capture()
        .expect("carrier survives purge")
        .counts();

    let capture = purged.take_structural_capture_for_test().unwrap();
    let mut solver = purged.into_solver_for_test();
    solver
        .bind_certificate_map(snapshot2)
        .expect("bind_certificate_map accepts the fresh certificate");
    let mut census = solver
        .checked_occurrences(snapshot2)
        .expect("the occurrence census enumerates the survivors");
    let scheduled_variables = structural_capture_tests::replay_approval_tests::accept_census_atoms(
        &mut census,
        &capture,
        snapshot2,
    );
    let census_records = census.len();
    let mut census_units = 0;
    let mut census_binaries = 0;
    let mut census_long = 0;
    let mut census_reasons = 0;
    let mut census_administrative = 0;
    let mut approved = 0;
    let mut approve_error = None;
    for ordinal in 0..census_records {
        let occurrence = census.occurrence(ordinal).unwrap();
        match census.source(&occurrence).unwrap() {
            CheckedOccurrenceSource::Unit { .. } => census_units += 1,
            CheckedOccurrenceSource::Binary { .. } => census_binaries += 1,
            CheckedOccurrenceSource::Long { .. } => census_long += 1,
            CheckedOccurrenceSource::Reason { .. } => census_reasons += 1,
        }
        if census.administrative_for_test(&occurrence) {
            census_administrative += 1;
        } else {
            let semantic = census.emission(&occurrence).unwrap().semantic().to_vec();
            census.certificate().raw_pending = Some(semantic);
        }
        if let Err(error) = census.approve(occurrence) {
            approve_error = Some(format!("{error:?}"));
            break;
        }
        approved += 1;
    }

    let (seal_error, retired, retire_error, activation, retired_consumers) = if approve_error
        .is_none()
    {
        match census.seal_retirement() {
            Ok(completion) => match solver.retire_after_replay(snapshot2, control, completion) {
                Ok((retired_solver, activation)) => {
                    let mut counts = std::collections::BTreeMap::new();
                    for consumer in retired_solver.consumers_for_test() {
                        *counts.entry(consumer.location.0).or_insert(0) += 1;
                    }
                    let summary = counts
                        .into_iter()
                        .map(|(kind, count)| format!("{kind}={count}"))
                        .collect();
                    (None, true, None, Some(activation), Some(summary))
                }
                Err(error) => (None, false, Some(format!("{error:?}")), None, None),
            },
            Err(error) => (Some(format!("{error:?}")), false, None, None, None),
        }
    } else {
        (None, false, None, None, None)
    };
    SecondCheckReport {
        first_counts,
        carrier_after_detach,
        carrier_after_attach,
        carrier_after_purge,
        new_capture_empty,
        scheduled_variables,
        census_records,
        census_units,
        census_binaries,
        census_long,
        census_reasons,
        census_administrative,
        approved,
        approve_error,
        seal_error,
        retired,
        retire_error,
        activation,
        retired_consumers,
    }
}

#[test]
fn combined_second_check_pop_variant() {
    let (mut session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = combined_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, COMBINED_POP_CHILD);
    assert!(snapshot2.scope().is_live());
    let report = combined_second_check(owner, &snapshot2, &control);
    assert!(
        report.new_capture_empty,
        "the fresh checking certificate's capture is empty after attach"
    );
    assert_eq!(
        (
            report.census_records,
            report.census_units,
            report.census_binaries,
            report.census_long,
            report.census_reasons,
            report.census_administrative,
            report.approved
        ),
        (28, 1, 18, 8, 1, 0, 28),
        "the occurrence census enumerates the surviving consumers"
    );
    assert!(report.approve_error.is_none(), "every occurrence approves");
    assert!(report.seal_error.is_none(), "seal_retirement accepts");
    assert!(report.retired, "retire_after_replay retires the old check");
    assert!(
        report.retire_error.is_none(),
        "exact refusal: {:?}",
        report.retire_error
    );
    eprintln!(
        "C2F pop variant: first={:?} detach={:?} attach={:?} purge={:?} \
         new_capture_empty={} scheduled={} census(records={}, units={}, \
         binary={}, long={}, reason={}, administrative={}) approved={} \
         approve_error={:?} seal_error={:?} retired={} retire_error={:?} \
         activation={:?} retired_consumers={:?}",
        report.first_counts,
        report.carrier_after_detach,
        report.carrier_after_attach,
        report.carrier_after_purge,
        report.new_capture_empty,
        report.scheduled_variables,
        report.census_records,
        report.census_units,
        report.census_binaries,
        report.census_long,
        report.census_reasons,
        report.census_administrative,
        report.approved,
        report.approve_error,
        report.seal_error,
        report.retired,
        report.retire_error,
        report.activation,
        report.retired_consumers,
    );
}

#[test]
fn combined_second_check_assumption_variant() {
    let (mut session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = combined_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, COMBINED_ASSUME_P);
    assert!(snapshot2.scope().is_live());
    let report = combined_second_check(owner, &snapshot2, &control);
    assert!(
        report.new_capture_empty,
        "the fresh checking certificate's capture is empty after attach"
    );
    assert_eq!(
        (
            report.census_records,
            report.census_units,
            report.census_binaries,
            report.census_long,
            report.census_reasons,
            report.census_administrative,
            report.approved
        ),
        (28, 1, 18, 8, 1, 0, 28),
        "the occurrence census enumerates the surviving consumers"
    );
    assert!(report.approve_error.is_none(), "every occurrence approves");
    assert!(report.seal_error.is_none(), "seal_retirement accepts");
    assert!(report.retired, "retire_after_replay retires the old check");
    assert!(
        report.retire_error.is_none(),
        "exact refusal: {:?}",
        report.retire_error
    );
    eprintln!(
        "C2F assume-p variant: first={:?} detach={:?} attach={:?} purge={:?} \
         new_capture_empty={} scheduled={} census(records={}, units={}, \
         binary={}, long={}, reason={}, administrative={}) approved={} \
         approve_error={:?} seal_error={:?} retired={} retire_error={:?} \
         activation={:?} retired_consumers={:?}",
        report.first_counts,
        report.carrier_after_detach,
        report.carrier_after_attach,
        report.carrier_after_purge,
        report.new_capture_empty,
        report.scheduled_variables,
        report.census_records,
        report.census_units,
        report.census_binaries,
        report.census_long,
        report.census_reasons,
        report.census_administrative,
        report.approved,
        report.approve_error,
        report.seal_error,
        report.retired,
        report.retire_error,
        report.activation,
        report.retired_consumers,
    );
}
