use super::super::super::replay_plan::ReplayPlan;
use super::super::super::structural_transfer::CaptureCarrier;
use super::*;
use crate::engine::sat::certificate::NoLrat;
use crate::engine::sat::transport::PurgedRetainedSolver;

pub(super) fn replay_pair<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> (
    CaptureCarrier,
    PurgedRetainedSolver<'a, TheoryHub<UfOnly>, RetainedCheckingCertificate<'a>>,
) {
    let (mut detached, _) = owner.detach_for_check(snapshot, control).unwrap();
    let capture = detached.take_structural_capture_for_test().unwrap();
    let mut next = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    next.control = Some(control);
    let attached = detached.attach(next, snapshot, control).unwrap();
    let purged = attached.purge(snapshot, control).unwrap();
    (capture, purged.into_solver_for_test())
}

pub(super) fn checked_sat_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    checked_search_owner(snapshot, control, dag, true)
}

pub(super) fn checked_search_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    satisfiable: bool,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(
        matches!(answer, SolveResult::Sat) && satisfiable
            || matches!(answer, SolveResult::Unsat) && !satisfiable
    );
    let true_lit = encoder.true_lit;
    RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
}

#[test]
fn replay_plan_omits_the_popped_assertion_and_covers_every_survivor() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(push 1)(assert p)(check-sat)",
    );
    let popped = first.assertions()[1].id;
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).expect("surviving closure is replayable");
    assert_eq!(plan.occurrences.len(), census.len());
    assert!(plan.occurrences.iter().flatten().count() > 1);
    assert!(plan.records.len() < capture.graph().introductions().len());
    assert!(plan.records.iter().all(|&index| !matches!(
        &capture.graph().introductions()[index],
        IntroductionRecipe::Root { occurrence: InputOccurrence::Assertion(id), .. }
        | IntroductionRecipe::OriginalRoot { occurrence: InputOccurrence::Assertion(id), .. }
        if *id == popped
    )));
    assert!(census.certificate().ready_for_search());
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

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

pub(super) fn combined_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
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

    let activation = encoder.engine.solver.certificate.activation_prefix();
    let p_lit = encoder.lit(p);
    let learned = encoder.solver.learn_decision_for_test(&activation, p_lit);
    assert!(!learned.is_local());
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

    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(matches!(answer, SolveResult::Sat));

    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    RetainedEngine::from_solver(solver, true_lit)
}

#[test]
fn replay_plan_combined_survivors_have_producers_and_recheck() {
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p))");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let raw: Vec<_> = census
        .planning_records()
        .map(|(source, emission, administrative)| (source, emission.raw().to_vec(), administrative))
        .collect();
    let plan = ReplayPlan::build(&capture, &census).expect("combined surviving closure");
    assert!(raw
        .iter()
        .any(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Unit { .. })));
    assert!(raw
        .iter()
        .any(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Long { .. })));
    assert!(raw
        .iter()
        .any(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Reason { .. })));
    let binaries: Vec<_> = raw
        .iter()
        .enumerate()
        .filter(|(_, (source, _, _))| matches!(source, CheckedOccurrenceSource::Binary { .. }))
        .collect();
    assert!(!binaries.is_empty());
    for (index, (_, body, _)) in &binaries {
        let mut canonical = body.clone();
        canonical.sort_unstable();
        assert!(binaries.iter().any(|(other, (_, mirror, _))| {
            let mut mirror = mirror.clone();
            mirror.sort_unstable();
            other != index
                && canonical == mirror
                && plan.occurrences[*index] == plan.occurrences[*other]
        }));
    }
    assert!(capture
        .graph()
        .introductions()
        .iter()
        .any(|recipe| matches!(recipe, IntroductionRecipe::Orbit(_))));
    assert!(plan.records.iter().any(|&index| matches!(
        capture.graph().introductions()[index],
        IntroductionRecipe::TrustedLearned { .. }
    )));
    for (index, recipe) in capture.graph().introductions().iter().enumerate() {
        if let IntroductionRecipe::OriginalRoot {
            occurrence: InputOccurrence::Assertion(id),
            ..
        } = recipe
        {
            if second.contains_assertion(*id) {
                assert!(
                    plan.records.contains(&index),
                    "current original record {index}"
                );
            }
        }
    }
    assert!(census.certificate().ready_for_search());
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

#[test]
fn replay_plan_folded_parents_and_duplicate_zero_clause_roots_recheck() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert true)(assert p)(assert p)(assert (xor (not p) q r))(assert (or p (not p)))(assert (or p (not p)))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (and p q) r))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (or (= a b c) p))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (or (distinct a b c) p))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and (or p q) (or p q)) r))(check-sat)",
    ] {
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        rebuild_selected_records::<NoLrat>(
            &second,
            capture.graph(),
            &plan.records,
            UnsatEvidenceLevel::Lemma,
            true,
        );
        for (index, recipe) in capture.graph().introductions().iter().enumerate() {
            if matches!(recipe, IntroductionRecipe::OriginalRoot { .. })
                || matches!(recipe, IntroductionRecipe::Root { clauses, .. } if clauses.is_empty())
            {
                assert!(plan.records.contains(&index), "{recipe:?}");
            }
        }
    }
}

fn encoded_steer_prefix<'s>(
    snapshot: &'s QuerySnapshot,
    control: &'s CheckControl,
    dag: &'s Dag,
) -> (
    Encoder<'s, RetainedCheckingCertificate<'s>>,
    ArtifactId,
    Var,
    Lit,
    ArtifactId,
) {
    let or_not_g_t = dag.args(dag.assertions[4])[0];
    assert_eq!(dag.node(or_not_g_t).operator, Operator::Or);
    let not_g = dag.args(or_not_g_t)[0];
    assert_eq!(dag.node(not_g).operator, Operator::Not);
    let g_node = dag.args(not_g)[0];
    assert_eq!(dag.node(g_node).operator, Operator::Equal);

    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.assert_implied_equalities().unwrap() > 0);
    assert!(encoder.solver.certificate.ready_for_search());
    encoder
        .solver
        .validate_artifact_admission(snapshot)
        .unwrap();
    encoder.candidate.validate_for(&encoder.solver).unwrap();
    encoder.bind_certificate_nodes();

    let a_eq = encoder
        .solver
        .certificate
        .structural_capture
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::EqualityLearning)
        .expect("equality learning clause captured")
        .artifact;
    let g_var = encoder.lit(g_node).var();

    let activation = encoder.engine.solver.certificate.activation_prefix();
    let not_p = dag.args(dag.assertions[6])[0];
    let p_lit = encoder.lit(dag.args(not_p)[0]);
    let learned = encoder.solver.learn_decision_for_test(&activation, p_lit);
    assert!(!learned.is_local());

    (encoder, a_eq, g_var, p_lit, learned)
}

struct DeletionRecord {
    deleted: Vec<(ArtifactId, u32, Vec<Lit>)>,
}

fn steered_deletion(
    encoder: &mut Encoder<RetainedCheckingCertificate<'_>>,
    p_lit: Lit,
    learned: ArtifactId,
) -> DeletionRecord {
    let trail = encoder.solver.trail_dump_for_test();
    assert!(
        trail.iter().all(|(_, level, _)| *level == 0),
        "solver at level 0 with no pending work: {trail:?}"
    );

    let consumers = encoder.solver.consumers_for_test();
    let not_p = !p_lit;
    let learned_clause = consumers
        .iter()
        .find(|consumer| consumer.artifact == learned && consumer.lits.contains(&not_p))
        .expect("the steered learned clause is stored");
    assert_eq!(
        learned_clause.location.0, "binary",
        "the two-literal learned clause is stored in the binary storage: {consumers:?}"
    );

    let not_p_clauses: Vec<_> = consumers
        .iter()
        .filter(|consumer| {
            consumer.location.0 == "original"
                && consumer.lits.len() == 3
                && consumer.lits.contains(&not_p)
        })
        .collect();
    assert_eq!(
        not_p_clauses.len(),
        2,
        "exactly the two not-p Boolean originals are 3-literal longs: {consumers:?}"
    );
    let (first, second) = (&not_p_clauses[0], &not_p_clauses[1]);
    let guard = first
        .lits
        .iter()
        .find(|lit| **lit != not_p && second.lits.contains(lit))
        .copied()
        .expect("the two not-p originals share the root-and-ancestor guard");
    let other_first = first
        .lits
        .iter()
        .find(|lit| **lit != not_p && **lit != guard)
        .copied()
        .expect("first Boolean original has a second Boolean literal");
    let other_second = second
        .lits
        .iter()
        .find(|lit| **lit != not_p && **lit != guard)
        .copied()
        .expect("second Boolean original has a second Boolean literal");
    let (q_var, r_var) = (other_first.var(), other_second.var());
    let survivor = consumers
        .iter()
        .find(|consumer| {
            consumer.location.0 == "original"
                && consumer.lits.len() == 3
                && !consumer.lits.contains(&not_p)
                && consumer.lits.contains(&!q_var.pos())
                && consumer.lits.contains(&!r_var.pos())
        })
        .expect("the (not q) or (not r) original is stored");

    let long_before: Vec<(ArtifactId, u32, Vec<Lit>)> = consumers
        .iter()
        .filter(|consumer| matches!(consumer.location.0, "original" | "learned" | "explanation"))
        .map(|consumer| {
            (
                consumer.artifact,
                consumer.location.1 as u32,
                consumer.lits.clone(),
            )
        })
        .collect();

    let deleted: Vec<(ArtifactId, u32, Vec<Lit>)> = not_p_clauses
        .iter()
        .map(|consumer| {
            (
                consumer.artifact,
                consumer.location.1 as u32,
                consumer.lits.clone(),
            )
        })
        .collect();
    for &(_, cref, _) in &deleted {
        encoder.solver.delete_clause_for_test(cref);
    }
    let (deleted_originals, deleted_learnts, deleted_explanations) =
        encoder.solver.deleted_clauses_for_test();
    assert_eq!(
        (deleted_originals, deleted_learnts, deleted_explanations),
        (2, 0, 0),
        "exactly the two deleted Boolean originals"
    );

    encoder.solver.collect_garbage_for_test();

    let consumers_after = encoder.solver.consumers_for_test();
    let long_after: Vec<(ArtifactId, u32, Vec<Lit>)> = consumers_after
        .iter()
        .filter(|consumer| matches!(consumer.location.0, "original" | "learned" | "explanation"))
        .map(|consumer| {
            (
                consumer.artifact,
                consumer.location.1 as u32,
                consumer.lits.clone(),
            )
        })
        .collect();
    for &(artifact, _, ref body) in &deleted {
        assert!(
            long_after.iter().all(|(a, _, _)| *a != artifact),
            "deleted clause {artifact:?} {body:?} is absent after deletion"
        );
    }
    let survivor_after = long_after
        .iter()
        .find(|(artifact, _, _)| *artifact == survivor.artifact)
        .expect("the surviving Boolean original is still stored");
    assert_eq!(
        survivor_after.2, survivor.lits,
        "the surviving clause keeps its body: {survivor:?} vs {survivor_after:?}"
    );
    let mut moved = 0;
    for (artifact, old_ref, body) in &long_before {
        let Some((_, new_ref, new_body)) = long_after.iter().find(|(a, _, _)| a == artifact) else {
            continue;
        };
        assert_eq!(new_body, body, "body unchanged for {artifact:?}");
        if new_ref != old_ref {
            moved += 1;
        }
    }
    let first_deleted = deleted
        .iter()
        .map(|(_, cref, _)| *cref)
        .min()
        .expect("the two deleted clauses are named");
    let gap_survivors: Vec<&(ArtifactId, u32, Vec<Lit>)> = long_before
        .iter()
        .filter(|(artifact, old, _)| {
            *old >= first_deleted && long_after.iter().any(|(a, _, _)| a == artifact)
        })
        .collect();
    assert_eq!(
        moved,
        gap_survivors.len(),
        "every surviving long stored past the deletion gap moved to a new \
         CRef, and only those: moved={moved} gap survivors={gap_survivors:?}"
    );
    for (artifact, old, body) in &gap_survivors {
        let (_, new, new_body) = long_after
            .iter()
            .find(|(a, _, _)| a == artifact)
            .expect("the gap survivor is still stored");
        assert_ne!(
            new, old,
            "the gap survivor {artifact:?} kept its old CRef {old}"
        );
        assert_eq!(
            new_body, body,
            "the gap survivor {artifact:?} keeps its body"
        );
    }

    let capture = &encoder.solver.certificate.structural_capture;
    let single_query_bodies =
        |longs: &[(ArtifactId, u32, Vec<Lit>)]| -> std::collections::BTreeSet<Vec<Lit>> {
            longs
                .iter()
                .filter(|(artifact, _, _)| {
                    capture.artifacts().iter().any(|owned| {
                        owned.id == *artifact
                            && matches!(
                                owned.metadata.validity(),
                                crate::engine::artifact::ValidityContext::SingleQuery(_)
                            )
                    })
                })
                .map(|(_, _, body)| body.clone())
                .collect()
        };
    let single_query_before = single_query_bodies(&long_before);
    let single_query_after = single_query_bodies(&long_after);
    assert_eq!(
        single_query_before.len(),
        1,
        "the SingleQuery-valid symmetry long exists before deletion: {long_before:?}"
    );
    assert_eq!(
        single_query_after, single_query_before,
        "the SingleQuery-valid symmetry long survives collect_garbage with its \
         body: before={single_query_before:?} after={single_query_after:?}"
    );
    let equality_artifacts: Vec<_> = capture
        .clauses()
        .iter()
        .filter(|clause| clause.source == ClauseSource::EqualityLearning)
        .map(|clause| clause.artifact)
        .collect();
    assert_eq!(equality_artifacts.len(), 1);
    let equality_binaries = |rows: &[crate::engine::sat::observe::Consumer]| {
        rows.iter()
            .filter(|consumer| {
                consumer.location.0 == "binary" && equality_artifacts.contains(&consumer.artifact)
            })
            .map(|consumer| (consumer.artifact, consumer.lits.clone()))
            .collect::<Vec<_>>()
    };
    let equality_before = equality_binaries(&consumers);
    assert_eq!(equality_before.len(), 2, "both equality binary mirrors");
    assert_eq!(equality_binaries(&consumers_after), equality_before);
    let equality_metadata = capture
        .artifacts()
        .iter()
        .find(|owned| owned.id == equality_artifacts[0])
        .unwrap();
    assert!(matches!(
        equality_metadata.metadata.validity(),
        ValidityContext::Scoped(_)
    ));
    for &(artifact, _, _) in &deleted {
        let _record = capture
            .clauses()
            .iter()
            .find(|clause| clause.artifact == artifact)
            .expect("the capture retains the deleted clause's record");
        assert!(
            capture.artifacts().iter().any(|owned| owned.id == artifact),
            "the capture retains the deleted clause's owned artifact copy"
        );
    }

    DeletionRecord { deleted }
}
fn explained_after_deletion<'s>(
    snapshot: &'s QuerySnapshot,
    control: &'s CheckControl,
    dag: &'s Dag,
) -> (
    RetainedEngine<RetainedCheckingCertificate<'s>>,
    DeletionRecord,
    ArtifactId,
    u32,
) {
    let (mut encoder, a_eq, g_var, p_lit, learned) = encoded_steer_prefix(snapshot, control, dag);
    let record = steered_deletion(&mut encoder, p_lit, learned);

    let activation = encoder.engine.solver.certificate.activation_prefix();
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let level = encoder
        .solver
        .explain_theory_assignment_for_test(&assumptions, g_var)
        .expect("the explanation drive fails inside the retained certificate")
        .expect("G is theory-assigned at a nonroot level in the first ordinary query");
    assert!(level > 0);

    encoder.solver.certificate.promote_transient();

    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    (
        RetainedEngine::from_solver(solver, true_lit),
        record,
        a_eq,
        level,
    )
}

#[test]
fn replay_plan_deleted_antecedents_keep_the_transient_producer() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let (owner, deletion, _, _) = explained_after_deletion(&first, &control, &dag);
    assert!(owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .any(|recipe| matches!(recipe, IntroductionRecipe::Theory(_))));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    for (_, emission, _) in census.planning_records() {
        assert!(deletion
            .deleted
            .iter()
            .all(|(artifact, _, _)| *artifact != emission.artifact()));
    }
    assert!(plan.records.iter().any(|&index| matches!(
        capture.graph().introductions()[index],
        IntroductionRecipe::TrustedLearned { .. }
    )));
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

fn assert_missing(
    capture: &CaptureCarrier,
    census: &mut crate::engine::sat::retained::CheckedOccurrenceSnapshot<
        '_,
        RetainedCheckingCertificate<'_>,
    >,
) {
    assert!(matches!(
        ReplayPlan::build(capture, census),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

fn malformed_needed_record(
    script: &str,
    select: impl Fn(&IntroductionRecipe) -> bool,
    damage: impl FnOnce(&mut IntroductionRecipe),
) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let good = ReplayPlan::build(&capture, &census).unwrap();
    let index = *good
        .records
        .iter()
        .find(|&&index| select(&capture.graph().introductions()[index]))
        .expect("needed provider exists");
    damage(&mut capture.graph_mut_for_test().introductions_mut_for_test()[index]);
    assert_missing(&capture, &mut census);
}

const XOR_FIRST: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)";

#[test]
fn replay_plan_missing_scope_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { .. }),
        |recipe| {
            if let IntroductionRecipe::DefaultEncoding { scope, .. } = recipe {
                *scope = usize::MAX;
            }
        },
    );
}

#[test]
fn replay_plan_missing_derived_term_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Atom {
                    term: CapturedTerm::Derived(_),
                    ..
                }
            )
        },
        |recipe| {
            if let IntroductionRecipe::Atom { term, .. } = recipe {
                *term = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_variable_introduction_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Atom {
                    term: CapturedTerm::Original(_),
                    ..
                }
            )
        },
        |recipe| {
            if let IntroductionRecipe::Atom { variable, .. } = recipe {
                *variable = Var(u32::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_signed_alias_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| matches!(recipe, IntroductionRecipe::Alias { .. }),
        |recipe| {
            if let IntroductionRecipe::Alias { term, .. } = recipe {
                *term = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
    malformed_needed_record(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) q r))(check-sat)",
        |recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { literal, .. } if literal.is_negated()),
        |recipe| {
            if let IntroductionRecipe::DefaultEncoding { term, .. } = recipe {
                *term = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_default_provider_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { clauses, .. } if !clauses.is_empty()),
        |recipe| {
            if let IntroductionRecipe::DefaultEncoding { term, .. } = recipe {
                *term = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_auxiliary_is_a_read_only_refusal() {
    malformed_needed_record(
        XOR_FIRST,
        |recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { auxiliaries, .. } if !auxiliaries.is_empty()),
        |recipe| {
            if let IntroductionRecipe::DefaultEncoding { auxiliaries, .. } = recipe {
                auxiliaries[0].1 = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_equality_provider_is_a_read_only_refusal() {
    malformed_needed_record(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (distinct a b c))(check-sat)",
        |recipe| matches!(recipe, IntroductionRecipe::EqualityAtom { .. }),
        |recipe| {
            if let IntroductionRecipe::EqualityAtom { left, .. } = recipe {
                *left = CapturedTerm::Derived(usize::MAX);
            }
        },
    );
}

#[test]
fn replay_plan_missing_named_registry_entry_is_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    assert!(owner.solver.delete_sources_for_test(ArtifactId::LOCAL) > 0);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([second.assertions()[0].id], &second).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let named = solver.admit_replay_artifact_for_test(&second, &metadata);
    let clause_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| {
            matches!(
                capture.graph().introductions()[clause.record],
                IntroductionRecipe::DefaultEncoding { .. }
            )
        })
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(clause_index, named);
    {
        let census = solver.checked_occurrences(&second).unwrap();
        capture
            .graph_mut_for_test()
            .capture_artifact(named, census.planning_context().2, &mut || control.poll())
            .unwrap();
        capture.reseal_counts_for_test();
        assert!(ReplayPlan::build(&capture, &census).is_ok());
    }
    solver.remove_replay_artifact_for_test(named);
    let mut census = solver
        .checked_occurrences(&second)
        .expect("intrinsic local consumers still authenticate");
    assert_missing(&capture, &mut census);
}

#[test]
fn replay_plan_preserves_the_check_stop_without_revoking_the_sink() {
    use crate::check_control::{ResourceKind, StopReason};
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let stop = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert_eq!(control.exhaust(ResourceKind::Steps), Err(stop));
    assert!(matches!(ReplayPlan::build(&capture, &census),
        Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))) if reason == stop));
    assert!(census.certificate().failure.is_none());
}

#[test]
fn replay_plan_does_not_approve_any_occurrence() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.occurrences.iter().any(Option::is_some));
    assert!(matches!(
        census.seal_retirement(),
        Err(crate::engine::sat::transport::CheckedExecutionError::FailedOwner)
    ));
}

#[test]
fn replay_plan_persistent_theory_conflict_rechecks_after_unsat() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.records.iter().any(|&index| matches!(
        capture.graph().introductions()[index],
        IntroductionRecipe::Theory(_)
    )));
    assert!(plan
        .discoveries
        .contains(&super::super::super::replay_plan::ClauseDiscovery::Transient));
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

#[test]
fn replay_plan_unresolved_consumer_is_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let origin = *plan
        .occurrences
        .iter()
        .flatten()
        .find(|origin| {
            matches!(
                capture.graph().introductions()[origin.record],
                IntroductionRecipe::Root { .. }
            )
        })
        .unwrap();
    let IntroductionRecipe::Root { clauses, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[origin.record]
    else {
        unreachable!()
    };
    clauses[origin.ordinal as usize][0] = !clauses[origin.ordinal as usize][0];
    assert_missing(&capture, &mut census);
}

#[test]
fn replaying_all_records_is_refused_by_the_checker_for_a_popped_original() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(push 1)(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, _) = replay_pair(owner, &second, &control);
    let all: Vec<_> = (0..capture.graph().introductions().len()).collect();
    let Err((index, failure)) = try_rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &all,
        UnsatEvidenceLevel::Lemma,
        true,
    ) else {
        panic!("popped root was accepted")
    };
    assert!(matches!(
        capture.graph().introductions()[index],
        IntroductionRecipe::Root { .. }
    ));
    assert_eq!(
        failure,
        Some(crate::certify::CertificateOutcome::Rejected(
            crate::certify::CertificateError::InvalidOriginalRoot
        ))
    );
}

fn orbit_capture<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = capture_encoder(snapshot, control, dag);
    assert!(encoder.assert_symmetry_breaking() > 1);
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Sat
    ));
    let true_lit = encoder.true_lit;
    RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
}

#[test]
fn replay_closure_retains_earlier_positions_and_range_premises() {
    use super::super::super::replay_plan::NeededRecords;
    let body = super::super::super::tests::cases::SYMMETRY_CASES[0].1;
    let (mut session, first, control) =
        prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = orbit_capture(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let (index, block, position, premise) = capture
        .graph()
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            let IntroductionRecipe::Orbit(orbit) = recipe else {
                return None;
            };
            (orbit.position > 0).then_some((
                index,
                orbit.block,
                orbit.position,
                orbit.range_premise,
            ))
        })
        .expect("multiple positions in one orbit");
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]).unwrap();
    assert!(needed.contains(&premise));
    let earlier: Vec<_> = capture.graph().introductions().iter().enumerate().filter_map(|(index, recipe)| {
        matches!(recipe, IntroductionRecipe::Orbit(orbit) if orbit.block == block && orbit.position < position).then_some(index)
    }).collect();
    assert_eq!(earlier.len(), position as usize);
    assert!(earlier.iter().all(|index| needed.contains(index)));
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &needed,
        UnsatEvidenceLevel::Lemma,
        true,
    );
    let IntroductionRecipe::Orbit(orbit) =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[earlier[0]]
    else {
        unreachable!()
    };
    orbit.block = usize::MAX;
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_closure_missing_range_premise_is_a_preflight_refusal() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let index = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Orbit(_)))
        .unwrap();
    assert!(NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]).is_ok());
    capture
        .graph_mut_for_test()
        .set_orbit_range_premise_to(index, usize::MAX);
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_plan_exact_and_local_discovery_work_without_normalizations() {
    use super::super::super::replay_plan::ClauseDiscovery;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    capture.graph_mut_for_test().clear_normalizations_for_test();
    capture.reseal_counts_for_test();
    let census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.discoveries.contains(&ClauseDiscovery::Exact));
    assert!(plan.discoveries.contains(&ClauseDiscovery::Local));
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

#[test]
fn replay_plan_normalization_resolves_a_distinct_source_artifact() {
    use super::super::super::replay_plan::ClauseDiscovery;
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([second.assertions()[0].id], &second).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let source = solver.admit_replay_artifact_for_test(&second, &metadata);
    let census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = census
        .planning_records()
        .enumerate()
        .position(|(index, (role, _, _))| {
            matches!(
                role,
                crate::engine::sat::retained::CheckedOccurrenceSource::Long { .. }
            ) && before.discoveries[index] == ClauseDiscovery::Local
        })
        .expect("local long survives");
    let origin = before.occurrences[ordinal].unwrap();
    let body = match &capture.graph().introductions()[origin.record] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            clauses[origin.ordinal as usize].to_vec()
        }
        other => panic!("local gate expected: {other:?}"),
    };
    let clause_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(clause_index, source);
    let event = capture
        .graph_mut_for_test()
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| {
            let mut left = event.source.to_vec();
            left.sort_unstable();
            let mut right = body.clone();
            right.sort_unstable();
            left == right
        })
        .unwrap();
    event.source_artifact = source;
    event.outcome = RootNormalizationOutcome::Simplified(ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .capture_artifact(source, census.planning_context().2, &mut || control.poll())
        .unwrap();
    capture.reseal_counts_for_test();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert_eq!(plan.occurrences[ordinal], Some(origin));
    assert_eq!(plan.discoveries[ordinal], ClauseDiscovery::Normalization);
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

#[test]
fn replay_plan_root_ancestry_resolves_a_local_original_unit() {
    use super::super::super::replay_plan::ClauseDiscovery;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = census
        .planning_records()
        .position(|(source, _, _)| {
            matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
            )
        })
        .unwrap();
    let origin = before.occurrences[ordinal].unwrap();
    let clause_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(clause_index, ArtifactId::LOCAL);
    capture.graph_mut_for_test().clear_normalizations_for_test();
    capture.reseal_counts_for_test();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert_eq!(plan.occurrences[ordinal], Some(origin));
    assert_eq!(plan.discoveries[ordinal], ClauseDiscovery::RootConsequence);
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
}

#[test]
fn replay_closure_tracks_scoped_assumption_terms_and_identity() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = {
        let mut encoder = capture_encoder(&first, &control, &dag);
        assert!(encoder.assert_implied_equalities().unwrap() > 0);
        assert!(encoder
            .solver
            .certificate
            .scope(&first, dag.assumption_metadata(0))
            .is_some());
        encoder.bind_certificate_nodes();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        assert!(matches!(
            encoder.solver.solve(&assumptions, &mut || false),
            SolveResult::Sat
        ));
        let true_lit = encoder.true_lit;
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
    };
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let scope = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| {
            matches!(
        recipe, IntroductionRecipe::Scope { assumptions, .. } if !assumptions.is_empty())
        })
        .unwrap();
    let IntroductionRecipe::Scope { assumptions, .. } = &capture.graph().introductions()[scope]
    else {
        unreachable!()
    };
    let accepted = capture.graph().binding().assumptions();
    assert_eq!(assumptions.len(), accepted.len());
    for (owned, accepted) in assumptions.iter().zip(accepted) {
        assert_eq!(owned.ordinal, accepted.ordinal);
        assert_eq!(owned.negated, accepted.negated);
        assert_eq!(
            owned.term,
            CapturedTerm::Original(first.ir_id(accepted.term).unwrap())
        );
        assert_eq!(
            owned.atom,
            CapturedTerm::Original(first.ir_id(accepted.atom).unwrap())
        );
    }
    assert!(NeededRecords::close_for_test(capture.graph(), &first, &control, &[scope]).is_ok());
    let IntroductionRecipe::Scope { assumptions, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[scope]
    else {
        unreachable!()
    };
    assumptions[0].ordinal = u32::MAX;
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &first, &control, &[scope]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_plan_missing_nested_theory_term_is_a_read_only_refusal() {
    use super::super::super::structural_capture::{CapturedUfNode, CapturedUfStep};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(push 1)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let index = *plan
        .records
        .iter()
        .find(|&&index| {
            matches!(
                capture.graph().introductions()[index],
                IntroductionRecipe::Theory(_)
            )
        })
        .unwrap();
    let IntroductionRecipe::Theory(theory) =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[index]
    else {
        unreachable!()
    };
    let step = theory
        .steps
        .first_mut()
        .expect("congruence witness has nested steps");
    match step {
        CapturedUfStep::Congruence { left, .. } => {
            *left = CapturedUfNode::Term(CapturedTerm::Derived(usize::MAX))
        }
        CapturedUfStep::EqualityTrue { node }
        | CapturedUfStep::EqualityFalse { node }
        | CapturedUfStep::EqualityArguments { node } => {
            *node = CapturedUfNode::Term(CapturedTerm::Derived(usize::MAX))
        }
    }
    assert_missing(&capture, &mut census);
}

#[test]
fn replay_closure_requires_backward_dependencies() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let index = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Orbit(_)))
        .unwrap();
    assert!(NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]).is_ok());
    capture
        .graph_mut_for_test()
        .set_orbit_range_premise_to(index, index);
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[index]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::CyclicRecipe
            )
        ))
    ));
}

#[test]
fn replay_closure_keeps_and_requires_the_truth_definition() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let seed = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::DefaultEncoding { .. }))
        .unwrap();
    let truth = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::LocalTruth)
        .unwrap()
        .record;
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[seed]).unwrap();
    assert!(
        needed.contains(&truth),
        "truth definition is read without a survivor seed"
    );
    rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &needed,
        UnsatEvidenceLevel::Lemma,
        true,
    );
    let IntroductionRecipe::Definition { term, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[truth]
    else {
        unreachable!()
    };
    *term = CapturedTerm::Derived(usize::MAX);
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[seed]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_plan_rejects_a_failed_or_truncated_carrier_without_sink_mutation() {
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    for truncated in [false, true] {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let mut census = solver.checked_occurrences(&second).unwrap();
        assert!(ReplayPlan::build(&capture, &census).is_ok());
        let reason = if truncated {
            capture.truncate_introductions_for_test(capture.graph().introductions().len() - 1);
            ReplayIncompatibility::InvalidRecipe
        } else {
            capture.latch_failure_for_test(ReplayIncompatibility::AlienRecipe);
            ReplayIncompatibility::AlienRecipe
        };
        assert!(matches!(ReplayPlan::build(&capture, &census),
            Err(RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(actual))) if actual == reason));
        assert!(census.certificate().failure.is_none());
        assert!(census.certificate().ready_for_search());
    }
}

#[test]
fn replay_closure_rebinds_a_selected_later_orbit_block() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const f V)(declare-const y V)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (distinct d e f))(assert (or (= y d) (= y e) (= y f)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = orbit_capture(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, _) = replay_pair(owner, &second, &control);
    let blocks: std::collections::BTreeSet<_> = capture
        .graph()
        .introductions()
        .iter()
        .filter_map(|recipe| match recipe {
            IntroductionRecipe::Orbit(orbit) => Some(orbit.block),
            _ => None,
        })
        .collect();
    assert!(
        blocks.len() > 1,
        "distinct sorts produce distinct orbit blocks"
    );
    let later = *blocks.last().unwrap();
    assert!(later > 0);
    let seed = capture
        .graph()
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| {
            matches!(recipe, IntroductionRecipe::Orbit(orbit) if orbit.block == later)
                .then_some(index)
        })
        .next_back()
        .unwrap();
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[seed]).unwrap();
    assert!(needed.iter().all(|&index| !matches!(
        capture.graph().introductions()[index], IntroductionRecipe::Orbit(ref orbit) if orbit.block != later)));
    let summary = rebuild_selected_records::<NoLrat>(
        &second,
        capture.graph(),
        &needed,
        UnsatEvidenceLevel::Lemma,
        true,
    );
    let mut expected =
        CheckingCertificate::<NoLrat>::with_level(&second, UnsatEvidenceLevel::Lemma);
    let first_block = expected.builder.begin_qf_uf_orbit_block_v1();
    assert!(!summary.orbit_blocks.is_empty());
    assert!(summary
        .orbit_blocks
        .iter()
        .all(|&(_, block)| block == first_block));
}

#[test]
fn replay_plan_root_fallback_is_unique_and_lineage_bound() {
    use super::super::super::replay_plan::{ClauseDiscovery, ClauseOrigin, NeededRecords};
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    for damage in 0..3 {
        let (mut session, first, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let before = ReplayPlan::build(&capture, &census).unwrap();
        let ordinal = census
            .planning_records()
            .position(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Unit { .. }))
            .unwrap();
        let origin = before.occurrences[ordinal].unwrap();
        let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
        let artifact = emission.artifact();
        assert!(!artifact.is_local());
        let first_clause = capture
            .graph()
            .clauses()
            .iter()
            .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
            .unwrap();
        let second_clause = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .find_map(|(i, clause)| {
                matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::Root { .. }
                )
                .then_some((i, clause.record, clause.ordinal, clause.artifact))
            })
            .unwrap();
        assert_ne!(origin.record, second_clause.1);
        assert!(!emission.ancestry_contains(second_clause.3));
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[second_clause.1] {
            IntroductionRecipe::Root { clauses, .. } => {
                clauses[second_clause.2 as usize] = emission.semantic().into()
            }
            _ => unreachable!(),
        }
        let first_artifact = match damage {
            0 => second_clause.3,
            1 => ArtifactId::LOCAL,
            2 => artifact,
            _ => unreachable!(),
        };
        let second_artifact = if damage == 2 {
            artifact
        } else {
            ArtifactId::LOCAL
        };
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(first_clause, first_artifact);
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(second_clause.0, second_artifact);
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
        let (_, _, _, view) = census.planning_context();
        capture.validate(view.transaction()).unwrap();
        let result = NeededRecords::resolve_for_test(
            capture.graph(),
            &second,
            &control,
            source,
            emission,
            view,
        );
        if damage == 0 {
            let (resolved, discovery, _) = result.unwrap().unwrap();
            assert_eq!(
                resolved,
                ClauseOrigin {
                    record: second_clause.1,
                    ordinal: second_clause.2,
                }
            );
            assert_eq!(discovery, ClauseDiscovery::RootConsequence);
        } else {
            assert!(
                matches!(
                    result,
                    Err(crate::engine::retained::RetainedPreparationError::Rejected(
                        crate::engine::retained::ReuseRejection::CheckedReplay(
                            crate::engine::retained::ReplayIncompatibility::InvalidRecipe
                        )
                    ))
                ),
                "damage {damage} supplies two gate-satisfying origins"
            );
        }
        assert!(census.certificate().failure.is_none());
        assert!(census.certificate().ready_for_search());
    }
}

#[test]
fn replay_plan_two_local_body_equal_origins_are_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = before
        .discoveries
        .iter()
        .position(|discovery| {
            *discovery == super::super::super::replay_plan::ClauseDiscovery::Local
        })
        .unwrap();
    let origin = before.occurrences[ordinal].unwrap();
    let body = match &capture.graph().introductions()[origin.record] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            clauses[origin.ordinal as usize].clone()
        }
        other => panic!("local default gate expected: {other:?}"),
    };
    let donor = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| {
            clause.record != origin.record
                && matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::DefaultEncoding { .. }
                )
                && Some(clause.artifact) == capture.graph().local_context()
        })
        .map(|clause| (clause.record, clause.ordinal))
        .expect("another real local default encoding");
    match &mut capture.graph_mut_for_test().introductions_mut_for_test()[donor.0] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => clauses[donor.1 as usize] = body,
        _ => unreachable!(),
    }
    capture.graph_mut_for_test().clear_normalizations_for_test();
    capture.reseal_counts_for_test();
    assert!(matches!(
        ReplayPlan::build(&capture, &census),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::InvalidRecipe
            )
        ))
    ));
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// The two-check XOR capture, changed by hand: the second default encoding's first clause is
/// re-artifacted to the local emission marker, and an earlier local default encoding's first
/// clause body is set to that clause's body.
#[test]
fn replay_plan_exact_origin_wins_over_an_earlier_local_form() {
    use super::super::super::replay_plan::{ClauseDiscovery, ClauseOrigin, NeededRecords};
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let second_default = capture
        .graph()
        .clauses()
        .iter()
        .map(|clause| clause.record)
        .filter(|record| {
            matches!(
                capture.graph().introductions()[*record],
                IntroductionRecipe::DefaultEncoding { .. }
            )
        })
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .nth(1)
        .expect("two default encodings are captured");
    let ordinal = census
        .planning_records()
        .enumerate()
        .position(|(index, (source, _, _))| {
            matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Long { .. }
            ) && before.discoveries[index] == ClauseDiscovery::Local
                && before.occurrences[index]
                    == Some(ClauseOrigin {
                        record: second_default,
                        ordinal: 0,
                    })
        })
        .expect("the local long on the second default encoding survives");
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    assert!(emission.artifact().is_local());
    let body = match &capture.graph().introductions()[second_default] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => clauses[0].clone(),
        other => panic!("second default gate expected: {other:?}"),
    };
    let exact_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == second_default && clause.ordinal == 0)
        .unwrap();
    let donor = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .find(|(index, clause)| {
            *index < exact_index
                && clause.record != second_default
                && Some(clause.artifact) == capture.graph().local_context()
                && matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::DefaultEncoding { .. }
                )
        })
        .map(|(_, clause)| (clause.record, clause.ordinal))
        .expect("an earlier real local default encoding");
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(exact_index, ArtifactId::LOCAL);
    match &mut capture.graph_mut_for_test().introductions_mut_for_test()[donor.0] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => clauses[donor.1 as usize] = body,
        _ => unreachable!(),
    }
    let (_, _, _, view) = census.planning_context();
    capture.validate(view.transaction()).unwrap();
    let (origin, discovery, artifacts) =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view)
            .unwrap()
            .expect("the exact clause resolves the local emission");
    assert_eq!(
        origin,
        ClauseOrigin {
            record: second_default,
            ordinal: 0,
        }
    );
    assert_eq!(discovery, ClauseDiscovery::Exact);
    assert_eq!(artifacts, vec![ArtifactId::LOCAL]);
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// The two-check XOR capture, changed by hand: the original assertion clause is re-artifacted to
/// the capture's local context, the simplifying normalization event's source artifact is set to
/// that local context and its source to the emission's semantic body, and an earlier local
/// default encoding's first clause body is set to the emission's semantic body.
#[test]
fn replay_plan_two_normalization_origins_are_a_read_only_refusal() {
    use super::super::super::replay_plan::{ClauseOrigin, NeededRecords};
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let root = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::OriginalAssertion)
        .expect("the original assertion clause is captured");
    let root_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == root.record && clause.ordinal == root.ordinal)
        .unwrap();
    let ordinal = census
        .planning_records()
        .position(|(source, emission, _)| {
            matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Binary { .. }
            ) && emission.artifact() == root.artifact
        })
        .expect("the binary occurrence on the original assertion artifact");
    assert_eq!(
        before.occurrences[ordinal],
        Some(ClauseOrigin {
            record: root.record,
            ordinal: 0,
        })
    );
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let local = capture
        .graph()
        .local_context()
        .expect("the capture records its local context");
    let donor = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| {
            clause.record != root.record
                && Some(clause.artifact) == Some(local)
                && matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::DefaultEncoding { .. }
                )
        })
        .map(|clause| (clause.record, clause.ordinal))
        .expect("another real local default encoding");
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(root_index, local);
    match &mut capture.graph_mut_for_test().introductions_mut_for_test()[donor.0] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            clauses[donor.1 as usize] = Box::from(emission.semantic())
        }
        _ => unreachable!(),
    }
    let event = capture
        .graph_mut_for_test()
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| {
            matches!(
                event.outcome,
                crate::engine::sat::certificate::RootNormalizationOutcome::Simplified(id)
                    if id == emission.artifact()
            )
        })
        .expect("the normalization event simplifying the emission artifact");
    event.source_artifact = local;
    event.source = Box::from(emission.semantic());
    let (_, _, _, view) = census.planning_context();
    capture.validate(view.transaction()).unwrap();
    let result =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view);
    assert!(
        matches!(
            result,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
            ))
        ),
        "two normalization origins must refuse read-only, got {result:?}"
    );
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

const LINKED_FIRST: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)",
    "(declare-fun f (U) U)(declare-fun g (U) U)",
    "(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))",
    "(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))",
    "(check-sat-assuming (ab bc))",
);

#[derive(Debug)]
enum TransientDuplicateMismatch {
    None,
    Variant,
    Scope,
    RawGuard,
    SameOriginRawGuard,
    TargetKind,
    TrustedPair,
    ScopedThree,
}

/// The two-check linked capture under the defining assumptions, changed by hand: the original
/// assertion clause is re-artifacted to the local emission marker, the first two stored links
/// are re-artifacted to the emission's artifact with the emission's raw body as their target,
/// and both link records' theory clause bodies are set to the emission's semantic body.
fn transient_duplicate_plan_fixture(mismatch: TransientDuplicateMismatch) {
    transient_duplicate_plan_fixture_with_trusted(mismatch, 0);
}

fn transient_duplicate_plan_fixture_with_trusted(
    mismatch: TransientDuplicateMismatch,
    trusted: usize,
) {
    let count = if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
        3
    } else {
        2
    };
    let positions = (0..count).rev().take(trusted).collect::<Vec<_>>();
    transient_duplicate_plan_fixture_with_trusted_at(mismatch, &positions);
}

fn transient_duplicate_plan_fixture_with_trusted_at(
    mismatch: TransientDuplicateMismatch,
    trusted: &[usize],
) {
    transient_duplicate_plan_fixture_with_records(mismatch, trusted, None);
}

fn transient_duplicate_plan_fixture_with_records(
    mismatch: TransientDuplicateMismatch,
    trusted: &[usize],
    record_ids: Option<&[usize]>,
) {
    use super::super::super::replay_plan::{ClauseOrigin, NeededRecords};
    use super::super::super::structural_capture::{
        CapturedAtom, CapturedLiteral, CapturedTheory, TransientLinkTarget,
    };
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    let (mut session, first, control) = prepared_script(LINKED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (ab bc))");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let root = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::OriginalAssertion)
        .expect("the original assertion clause is captured");
    let root_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == root.record && clause.ordinal == root.ordinal)
        .unwrap();
    let target_kind = matches!(mismatch, TransientDuplicateMismatch::TargetKind);
    let three_links = matches!(
        mismatch,
        TransientDuplicateMismatch::SameOriginRawGuard | TransientDuplicateMismatch::ScopedThree
    );
    let ordinal = census
        .planning_records()
        .position(|(source, emission, _)| {
            if target_kind {
                matches!(
                    source,
                    crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
                ) && !emission.artifact().is_local()
                    && emission.raw().len() == 1
                    && emission.semantic().len() == 1
            } else {
                matches!(
                    source,
                    crate::engine::sat::retained::CheckedOccurrenceSource::Long { .. }
                ) && emission.artifact() == root.artifact
            }
        })
        .expect("the required real occurrence exists");
    if target_kind {
        assert!(before.occurrences[ordinal].is_some());
    } else {
        assert_eq!(
            before.occurrences[ordinal],
            Some(ClauseOrigin {
                record: root.record,
                ordinal: 0,
            })
        );
    }
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let artifact = emission.artifact();
    let mut link_records = capture
        .graph()
        .links()
        .iter()
        .map(|link| link.record)
        .take(
            if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
                3
            } else {
                2
            },
        )
        .collect::<Vec<_>>();
    assert_eq!(
        link_records.len(),
        if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
            3
        } else {
            2
        }
    );
    assert_eq!(
        link_records
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        link_records.len()
    );
    assert_ne!(link_records[0], link_records[1]);
    assert!(!link_records.contains(&root.record));
    if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
        let third = match &capture.graph().introductions()[link_records[0]] {
            IntroductionRecipe::Theory(theory) => {
                IntroductionRecipe::Theory(Box::new(CapturedTheory {
                    clause: theory.clause.clone(),
                    literals: theory.literals.clone(),
                    steps: theory.steps.clone(),
                    scope: theory.scope,
                }))
            }
            _ => unreachable!(),
        };
        capture.graph_mut_for_test().introductions_mut_for_test()[link_records[2]] = third;
    }
    if target_kind {
        let exact: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .filter_map(|(index, clause)| (clause.artifact == artifact).then_some(index))
            .collect();
        assert!(!exact.is_empty());
        for index in exact {
            capture
                .graph_mut_for_test()
                .set_clause_artifact_to(index, ArtifactId::LOCAL);
        }
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
    } else {
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(root_index, ArtifactId::LOCAL);
    }
    for link in capture
        .graph_mut_for_test()
        .links_mut_for_test()
        .iter_mut()
        .take(link_records.len())
    {
        link.artifact = artifact;
        link.target = TransientLinkTarget::Clause(Box::from(emission.raw()));
    }
    for &record in &link_records {
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[record] {
            IntroductionRecipe::Theory(theory) => {
                theory.clause = if target_kind {
                    emission
                        .semantic()
                        .iter()
                        .map(|literal| CapturedLiteral {
                            atom: CapturedAtom::SatVariable(literal.var()),
                            positive: !literal.is_negated(),
                        })
                        .collect()
                } else {
                    [
                        CapturedLiteral {
                            atom: CapturedAtom::SatVariable(Var(19)),
                            positive: false,
                        },
                        CapturedLiteral {
                            atom: CapturedAtom::SatVariable(Var(18)),
                            positive: false,
                        },
                    ]
                    .into()
                }
            }
            other => panic!("theory gate expected: {other:?}"),
        }
    }
    match mismatch {
        TransientDuplicateMismatch::None => {}
        TransientDuplicateMismatch::Variant | TransientDuplicateMismatch::TrustedPair => {
            let indices = if matches!(mismatch, TransientDuplicateMismatch::TrustedPair) {
                link_records.as_slice()
            } else {
                &link_records[1..]
            };
            for &index in indices {
                let replacement = match &capture.graph().introductions()[index] {
                    IntroductionRecipe::Theory(theory) => IntroductionRecipe::TrustedLearned {
                        clause: theory.clause.clone(),
                        scope: theory.scope,
                    },
                    _ => unreachable!(),
                };
                capture.graph_mut_for_test().introductions_mut_for_test()[index] = replacement;
            }
        }
        TransientDuplicateMismatch::Scope | TransientDuplicateMismatch::ScopedThree => {
            let scope = capture
                .graph()
                .introductions()
                .iter()
                .enumerate()
                .find_map(|(index, recipe)| {
                    (index < *link_records.iter().min().unwrap()
                        && matches!(recipe, IntroductionRecipe::Scope { .. }))
                    .then_some(index)
                })
                .expect("earlier captured scope exists");
            let indices = if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
                link_records.as_slice()
            } else {
                &link_records[1..]
            };
            for &index in indices {
                match &mut capture.graph_mut_for_test().introductions_mut_for_test()[index] {
                    IntroductionRecipe::Theory(theory) => {
                        assert!(theory.scope.is_none());
                        theory.scope = Some(scope);
                    }
                    _ => unreachable!(),
                }
            }
            if matches!(mismatch, TransientDuplicateMismatch::ScopedThree) {
                assert!(link_records.iter().all(|&index| matches!(
                    &capture.graph().introductions()[index],
                    IntroductionRecipe::Theory(theory) if theory.scope == Some(scope)
                )));
                eprintln!("transient three Theory records={link_records:?} scope=Some({scope})");
            }
        }
        TransientDuplicateMismatch::RawGuard | TransientDuplicateMismatch::SameOriginRawGuard => {
            let (_, _, _, view) = census.planning_context();
            let guard = emission
                .raw()
                .iter()
                .copied()
                .find(|literal| view.is_selector(literal.var()))
                .expect("real raw occurrence carries a selector guard");
            assert!(guard.is_negated());
            let body: Box<[_]> = emission
                .raw()
                .iter()
                .copied()
                .filter(|literal| *literal != guard)
                .collect();
            assert_ne!(canonical_clause(&body), canonical_clause(emission.raw()));
            let links = capture.graph_mut_for_test().links_mut_for_test();
            links[1].target = TransientLinkTarget::Clause(body.clone());
            if matches!(mismatch, TransientDuplicateMismatch::SameOriginRawGuard) {
                assert!(links.len() >= 3);
                links[1].record = link_records[0];
                links[2].record = link_records[1];
                links[2].artifact = artifact;
                links[2].target = TransientLinkTarget::Clause(body);
                assert_eq!(
                    links[..3]
                        .iter()
                        .map(|link| link.record)
                        .collect::<Vec<_>>(),
                    [link_records[0], link_records[0], link_records[1]]
                );
                assert_eq!(
                    links
                        .iter()
                        .filter(|link| link.artifact == artifact)
                        .count(),
                    3
                );
            }
        }
        TransientDuplicateMismatch::TargetKind => {
            assert_eq!(emission.raw(), emission.semantic());
            let links = capture.graph_mut_for_test().links_mut_for_test();
            links[1].target = TransientLinkTarget::RootUnit(emission.raw()[0]);
            assert!(
                matches!(&links[0].target, TransientLinkTarget::Clause(body) if body.as_ref() == emission.raw())
            );
            assert!(
                matches!(links[1].target, TransientLinkTarget::RootUnit(literal) if [literal] == emission.raw())
            );
        }
    }
    for &position in trusted {
        let record = link_records[position];
        let replacement = match &capture.graph().introductions()[record] {
            IntroductionRecipe::Theory(theory) => IntroductionRecipe::TrustedLearned {
                clause: theory.clause.clone(),
                scope: theory.scope,
            },
            _ => unreachable!(),
        };
        capture.graph_mut_for_test().introductions_mut_for_test()[record] = replacement;
    }
    let (_, _, _, view) = census.planning_context();
    capture.validate(view.transaction()).unwrap();
    if let Some(record_ids) = record_ids {
        assert_eq!(record_ids.len(), link_records.len());
        let recipes = link_records
            .iter()
            .map(|&record| capture.graph().introductions()[record].clone())
            .collect::<Vec<_>>();
        for (&record, recipe) in record_ids.iter().zip(recipes) {
            capture.graph_mut_for_test().introductions_mut_for_test()[record] = recipe;
        }
        for (link, &record) in capture
            .graph_mut_for_test()
            .links_mut_for_test()
            .iter_mut()
            .take(record_ids.len())
            .zip(record_ids)
        {
            link.record = record;
        }
        link_records = record_ids.to_vec();
    }
    let orders = if three_links {
        vec![
            vec![0, 1, 2],
            vec![0, 2, 1],
            vec![1, 0, 2],
            vec![1, 2, 0],
            vec![2, 0, 1],
            vec![2, 1, 0],
        ]
    } else {
        vec![vec![0, 1], vec![1, 0]]
    };
    let mut current: Vec<_> = (0..orders[0].len()).collect();
    for order in orders {
        if three_links {
            for (slot, &label) in order.iter().enumerate() {
                let previous = current.iter().position(|&item| item == label).unwrap();
                capture
                    .graph_mut_for_test()
                    .links_mut_for_test()
                    .swap(slot, previous);
                current.swap(slot, previous);
            }
        } else if order[0] == 1 {
            capture.graph_mut_for_test().links_mut_for_test().reverse();
        }
        let result = NeededRecords::resolve_for_test(
            capture.graph(),
            &second,
            &control,
            source,
            emission,
            view,
        );
        let indexed = NeededRecords::resolve_indexed_sequence_for_test(
            capture.graph(),
            &second,
            &control,
            &[(source, emission)],
            view,
        )
        .unwrap()
        .pop()
        .unwrap();
        assert_eq!(result, indexed, "scan and index agree for {mismatch:?}");
        let closure = NeededRecords::new(capture.graph(), &second, &control).unwrap();
        for indexed in [false, true] {
            assert_eq!(
                result,
                closure.tier_path_for_test(emission, view, false, indexed),
                "direct transient path indexed={indexed} fixture={mismatch:?} order={order:?}"
            );
        }

        if matches!(
            mismatch,
            TransientDuplicateMismatch::None
                | TransientDuplicateMismatch::Variant
                | TransientDuplicateMismatch::ScopedThree
        ) {
            let (origin, discovery, artifacts) =
                result.expect("equivalent origins resolve").unwrap();
            assert_eq!(
                origin,
                ClauseOrigin {
                    record: *link_records
                        .iter()
                        .filter(|&&record| matches!(
                            capture.graph().introductions()[record],
                            IntroductionRecipe::Theory(_)
                        ))
                        .min()
                        .unwrap(),
                    ordinal: 0
                }
            );
            assert_eq!(
                discovery,
                super::super::super::replay_plan::ClauseDiscovery::Transient
            );
            assert_eq!(artifacts, [artifact]);
            eprintln!("transient fixture={mismatch:?} order={order:?} records={link_records:?} chosen={origin:?}");
        } else {
            assert!(
                matches!(
                    result,
                    Err(RetainedPreparationError::Rejected(
                        ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
                    ))
                ),
                "non-equivalent origins must refuse, got {result:?}"
            );
            eprintln!("transient fixture={mismatch:?} order={order:?} result=InvalidRecipe");
        }
    }
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

#[test]
fn replay_plan_equivalent_transient_link_origins_choose_lowest_record() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::None);
}

#[test]
fn replay_plan_transient_mixed_origins_select_theory_in_every_order() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::Variant);
}

#[test]
fn replay_plan_transient_one_theory_two_trusted_select_theory_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(TransientDuplicateMismatch::ScopedThree, 2);
}

#[test]
fn replay_plan_transient_two_theory_one_trusted_select_lowest_theory_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(TransientDuplicateMismatch::ScopedThree, 1);
}

#[test]
fn replay_plan_transient_lower_trusted_record_selects_theory_in_both_paths() {
    transient_duplicate_plan_fixture_with_trusted_at(TransientDuplicateMismatch::None, &[0]);
}

#[test]
fn replay_plan_transient_middle_theory_record_wins_in_all_six_orders_and_both_paths() {
    transient_duplicate_plan_fixture_with_records(
        TransientDuplicateMismatch::ScopedThree,
        &[0, 2],
        Some(&[10, 11, 12]),
    );
}

#[test]
fn replay_plan_transient_mixed_scope_mismatch_refuses_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(TransientDuplicateMismatch::Scope, 1);
}

#[test]
fn replay_plan_transient_mixed_raw_guard_mismatch_refuses_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(TransientDuplicateMismatch::RawGuard, 1);
}

#[test]
fn replay_plan_transient_mixed_repeated_target_mismatch_refuses_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(
        TransientDuplicateMismatch::SameOriginRawGuard,
        1,
    );
}

#[test]
fn replay_plan_transient_mixed_target_kind_mismatch_refuses_in_every_order() {
    transient_duplicate_plan_fixture_with_trusted(TransientDuplicateMismatch::TargetKind, 1);
}

#[test]
fn replay_plan_transient_scope_mismatch_is_a_read_only_refusal() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::Scope);
}

#[test]
fn replay_plan_transient_raw_guard_mismatch_is_a_read_only_refusal() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::RawGuard);
}

#[test]
fn replay_plan_transient_same_origin_different_raw_targets_refuse_in_every_order() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::SameOriginRawGuard);
}

#[test]
fn replay_plan_transient_target_kind_mismatch_is_a_read_only_refusal() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::TargetKind);
}

#[test]
fn replay_plan_transient_trusted_learned_pair_is_a_read_only_refusal() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::TrustedPair);
}

#[test]
fn replay_plan_three_scoped_transient_theory_origins_choose_lowest_record() {
    transient_duplicate_plan_fixture(TransientDuplicateMismatch::ScopedThree);
}

/// The two-check linked capture under the defining assumptions, changed by hand: the original
/// assertion clause and the simplifying normalization event's source artifact are both set to
/// the capture's local context, the event's source is set to the emission's semantic body, the
/// first stored link is re-artifacted to the emission's artifact with the emission's raw body
/// as its target, and the link record's theory clause body is set to the emission's semantic
/// body.
#[test]
fn replay_plan_normalization_origin_wins_over_a_transient_link() {
    use super::super::super::replay_plan::{ClauseDiscovery, ClauseOrigin, NeededRecords};
    use super::super::super::structural_capture::{
        CapturedAtom, CapturedLiteral, TransientLinkTarget,
    };
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let (mut session, first, control) = prepared_script(LINKED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (ab bc))");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let root = capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::OriginalAssertion)
        .expect("the original assertion clause is captured");
    let root_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == root.record && clause.ordinal == root.ordinal)
        .unwrap();
    let root_record = root.record;
    let ordinal = census
        .planning_records()
        .position(|(source, emission, _)| {
            matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Long { .. }
            ) && emission.artifact() == root.artifact
        })
        .expect("the long occurrence on the original assertion artifact");
    assert_eq!(
        before.occurrences[ordinal],
        Some(ClauseOrigin {
            record: root.record,
            ordinal: 0,
        })
    );
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let artifact = emission.artifact();
    let local = capture
        .graph()
        .local_context()
        .expect("the capture records its local context");
    let record = capture.graph().links()[0].record;
    assert_ne!(record, root_record);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(root_index, local);
    let event = capture
        .graph_mut_for_test()
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| {
            matches!(
                event.outcome,
                RootNormalizationOutcome::Simplified(id) if id == artifact
            )
        })
        .expect("the normalization event simplifying the emission artifact");
    assert_eq!(event.source_artifact, artifact);
    event.source_artifact = local;
    event.source = Box::from(emission.semantic());
    let link = &mut capture.graph_mut_for_test().links_mut_for_test()[0];
    link.artifact = artifact;
    link.target = TransientLinkTarget::Clause(Box::from(emission.raw()));
    match &mut capture.graph_mut_for_test().introductions_mut_for_test()[record] {
        IntroductionRecipe::Theory(theory) => {
            theory.clause = [
                CapturedLiteral {
                    atom: CapturedAtom::SatVariable(Var(19)),
                    positive: false,
                },
                CapturedLiteral {
                    atom: CapturedAtom::SatVariable(Var(18)),
                    positive: false,
                },
            ]
            .into()
        }
        other => panic!("theory gate expected: {other:?}"),
    }
    let (_, _, _, view) = census.planning_context();
    capture.validate(view.transaction()).unwrap();
    let (origin, discovery, _) =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view)
            .unwrap()
            .expect("the normalization origin resolves the long occurrence");
    assert_eq!(
        origin,
        ClauseOrigin {
            record: root_record,
            ordinal: 0,
        }
    );
    assert_eq!(discovery, ClauseDiscovery::Normalization);
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

fn truth_definition_record(capture: &CaptureCarrier) -> usize {
    capture
        .graph()
        .clauses()
        .iter()
        .find(|clause| clause.source == ClauseSource::LocalTruth)
        .expect("the local truth clause is captured")
        .record
}

#[test]
fn replay_closure_requires_the_reflexive_truth_definition() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const p Bool)(assert (or (= a a) p))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let seed = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::ReflexiveEquality { .. }))
        .expect("the reflexive equality is captured");
    let truth = truth_definition_record(&capture);
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[seed]).unwrap();
    assert!(
        needed.contains(&truth),
        "reflexive equality reads the truth definition"
    );
    let IntroductionRecipe::Definition { term, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[truth]
    else {
        unreachable!()
    };
    *term = CapturedTerm::Derived(usize::MAX);
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[seed]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_closure_requires_the_ite_condition_and_pair_providers() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const c Bool)(declare-const a U)(declare-const b U)(declare-const x U)(assert (= (ite c a b) x))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let ite = plan
        .records
        .iter()
        .find(|&&index| {
            matches!(
                capture.graph().introductions()[index],
                IntroductionRecipe::TermIte { .. }
            )
        })
        .copied()
        .expect("the term ite record is needed by the plan");
    let IntroductionRecipe::TermIte { term: ite_term, .. } = &capture.graph().introductions()[ite]
    else {
        unreachable!()
    };
    let CapturedTerm::Original(ite_id) = ite_term else {
        unreachable!()
    };
    let (condition_id, then_id, otherwise_id) = {
        let term = second.ir_term(*ite_id).expect("the ite term is bound");
        let arguments = second
            .term(term)
            .expect("the ite term is data")
            .arguments
            .clone();
        let ids = arguments
            .iter()
            .map(|&term| second.ir_id(term).expect("the ite argument is original"))
            .collect::<Vec<_>>();
        (ids[0], ids[1], ids[2])
    };
    let condition = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Atom {
                    term: CapturedTerm::Original(id),
                    ..
                }
                    | IntroductionRecipe::DefaultEncoding {
                        term: CapturedTerm::Original(id),
                        ..
                    }
                if *id == condition_id
            )
        })
        .expect("the condition has a captured provider");
    assert!(
        plan.records.contains(&condition),
        "the condition provider is needed"
    );
    let pair = |expected_left: crate::engine::ir::IrId, expected_right: crate::engine::ir::IrId| {
        capture
            .graph()
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::EqualityAtom { left: l, right: r, .. }
                        | IntroductionRecipe::ReflexiveEquality { left: l, right: r, .. }
                    if (*l == CapturedTerm::Original(expected_left)
                        && *r == CapturedTerm::Original(expected_right))
                        || (*l == CapturedTerm::Original(expected_right)
                            && *r == CapturedTerm::Original(expected_left))
                )
            })
            .expect("the pair provider is captured")
    };
    let then_pair = pair(*ite_id, then_id);
    let otherwise_pair = pair(*ite_id, otherwise_id);
    assert!(
        plan.records.contains(&then_pair) && plan.records.contains(&otherwise_pair),
        "both ite pair providers are needed"
    );
    let IntroductionRecipe::EqualityAtom { left, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[otherwise_pair]
    else {
        unreachable!()
    };
    *left = CapturedTerm::Derived(usize::MAX);
    assert_missing(&capture, &mut census);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let IntroductionRecipe::Atom { term, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[condition]
    else {
        unreachable!()
    };
    *term = CapturedTerm::Derived(usize::MAX);
    assert_missing(&capture, &mut census);
}

#[test]
fn replay_closure_requires_the_orbit_clause_term_providers() {
    use super::super::super::replay_plan::NeededRecords;
    use super::super::super::structural_capture::CapturedAtom;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const f V)(declare-const y V)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (distinct d e f))(assert (or (= y d) (= y e) (= y f)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = orbit_capture(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let (orbit, atom) = capture
        .graph()
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            let IntroductionRecipe::Orbit(orbit) = recipe else {
                return None;
            };
            orbit.clause.iter().find_map(|literal| match literal.atom {
                CapturedAtom::Term(term) => Some((index, term)),
                CapturedAtom::SatVariable(_) => None,
            })
        })
        .expect("an orbit clause keeps a term atom");
    let provider = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Alias { term, .. }
                    | IntroductionRecipe::DefaultEncoding { term, .. }
                    | IntroductionRecipe::Atom { term, .. }
                    if *term == atom
            )
        })
        .expect("the orbit clause term has a captured provider");
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[orbit]).unwrap();
    assert!(
        needed.contains(&provider),
        "the orbit clause term provider is needed"
    );
    let recipe = &mut capture.graph_mut_for_test().introductions_mut_for_test()[provider];
    match recipe {
        IntroductionRecipe::Alias { term, .. }
        | IntroductionRecipe::DefaultEncoding { term, .. }
        | IntroductionRecipe::Atom { term, .. } => {
            *term = CapturedTerm::Derived(usize::MAX);
        }
        _ => unreachable!(),
    }
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[orbit]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

#[test]
fn replay_closure_requires_the_alias_operand_providers() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let (_alias, operand) = capture
        .graph()
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, reviewer)| {
            let IntroductionRecipe::Alias { term, .. } = reviewer else {
                return None;
            };
            let CapturedTerm::Derived(derived) = term else {
                return None;
            };
            let IntroductionRecipe::Term { arguments, .. } =
                &capture.graph().introductions()[*derived]
            else {
                return None;
            };
            arguments.first().copied().map(|term| (index, term))
        })
        .expect("the alias encodes a term with an original operand");
    let provider = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Atom { term, .. }
                    | IntroductionRecipe::Alias { term, .. }
                    | IntroductionRecipe::DefaultEncoding { term, .. }
                    if *term == operand
            )
        })
        .expect("the alias operand has a captured provider");
    assert!(
        plan.records.contains(&provider),
        "the alias operand provider is needed"
    );
    let recipe = &mut capture.graph_mut_for_test().introductions_mut_for_test()[provider];
    match recipe {
        IntroductionRecipe::Atom { term, .. }
        | IntroductionRecipe::Alias { term, .. }
        | IntroductionRecipe::DefaultEncoding { term, .. } => {
            *term = CapturedTerm::Derived(usize::MAX);
        }
        _ => unreachable!(),
    }
    assert_missing(&capture, &mut census);
}

/// The Alias arm requires the binding of every Bool operand of the term it encodes.
/// Seeding only the Alias leaves its operand's provider in the closure exactly when
/// the operand is bound; retargeting that provider to another captured term removes
/// the binding, so the closure refuses with MissingRecipe.
#[test]
fn replay_closure_alias_requires_each_bool_operand_binding() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let graph = capture.graph();
    let (alias, operand) = graph
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            let IntroductionRecipe::Alias { term, .. } = recipe else {
                return None;
            };
            let CapturedTerm::Derived(derived) = term else {
                return None;
            };
            let IntroductionRecipe::Term { arguments, .. } = &graph.introductions()[*derived]
            else {
                return None;
            };
            let operand = arguments.first().copied()?;
            matches!(operand, CapturedTerm::Original(_)).then_some((index, operand))
        })
        .expect("the alias encodes a term with an original Bool operand");
    let provider = (0..alias)
        .find(|&index| {
            matches!(
                &graph.introductions()[index],
                IntroductionRecipe::Atom { term, .. }
                    | IntroductionRecipe::Alias { term, .. }
                    | IntroductionRecipe::DefaultEncoding { term, .. }
                    if *term == operand
            )
        })
        .expect("the alias operand has a captured binding provider");
    let retarget = graph
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            if index == provider {
                return None;
            }
            match recipe {
                IntroductionRecipe::Atom { term, .. }
                | IntroductionRecipe::Alias { term, .. }
                | IntroductionRecipe::DefaultEncoding { term, .. } => {
                    matches!(term, CapturedTerm::Original(_))
                        .then_some(*term)
                        .filter(|&term| term != operand)
                }
                _ => None,
            }
        })
        .expect("another captured original term exists to retarget the provider");
    assert!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[alias]).is_ok(),
        "the alias closure is replayable while the operand is bound"
    );
    let IntroductionRecipe::Atom { term, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[provider]
    else {
        unreachable!();
    };
    *term = retarget;
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[alias]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

/// The TermIte arm requires the binding of the condition of the ite it encodes.
/// Seeding only the TermIte record leaves the condition's binding provider in the
/// closure; retargeting that provider to the then argument removes the condition's
/// binding, so the closure refuses with MissingRecipe.
#[test]
fn replay_closure_term_ite_requires_the_condition_binding() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const c Bool)(declare-const a U)(declare-const b U)(declare-const x U)(assert (= (ite c a b) x))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let graph = capture.graph();
    let ite = graph
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::TermIte { .. }))
        .expect("a term ite record is captured");
    let IntroductionRecipe::TermIte { term: ite_term, .. } = &graph.introductions()[ite] else {
        unreachable!()
    };
    let CapturedTerm::Original(ite_id) = ite_term else {
        unreachable!()
    };
    let arguments = {
        let term = second.ir_term(*ite_id).expect("the ite term is bound");
        second
            .term(term)
            .expect("the ite term is data")
            .arguments
            .clone()
    };
    let condition_id = second
        .ir_id(arguments[0])
        .expect("the condition is original");
    let retarget_id = second
        .ir_id(arguments[1])
        .expect("the then argument is original");
    let providers: Vec<usize> = (0..ite)
        .filter(|&index| {
            matches!(
                &graph.introductions()[index],
                IntroductionRecipe::Atom { term, .. }
                    | IntroductionRecipe::Alias { term, .. }
                    | IntroductionRecipe::DefaultEncoding { term, .. }
                if *term == CapturedTerm::Original(condition_id)
            )
        })
        .collect();
    assert!(
        !providers.is_empty(),
        "the condition has a captured binding provider"
    );
    let needed = NeededRecords::close_for_test(capture.graph(), &second, &control, &[ite]).unwrap();
    assert!(
        needed.contains(providers.last().unwrap()),
        "the condition binding provider is in the closure"
    );
    for &index in &providers {
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[index] {
            IntroductionRecipe::Atom { term, .. }
            | IntroductionRecipe::Alias { term, .. }
            | IntroductionRecipe::DefaultEncoding { term, .. } => {
                *term = CapturedTerm::Original(retarget_id);
            }
            _ => unreachable!(),
        }
    }
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[ite]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

/// The Proxy arm requires the binding of the term the proxy stands in for.
/// Seeding only the Proxy record leaves that term's binding provider in the
/// closure; retargeting every provider of the term to another captured term
/// removes the binding, so the closure refuses with MissingRecipe.
#[test]
fn replay_closure_proxy_requires_the_proxy_term_binding() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-fun f (Bool) U)(assert (= (f (not p)) (ite p a b)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, _) = replay_pair(owner, &second, &control);
    let graph = capture.graph();
    let proxy = graph
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Proxy { .. }))
        .expect("a proxy record is captured");
    let IntroductionRecipe::Proxy {
        term: proxy_term, ..
    } = &graph.introductions()[proxy]
    else {
        unreachable!()
    };
    let providers: Vec<usize> = (0..proxy)
        .filter(|&index| {
            matches!(
                &graph.introductions()[index],
                IntroductionRecipe::Atom { term, .. }
                    | IntroductionRecipe::Alias { term, .. }
                    | IntroductionRecipe::DefaultEncoding { term, .. }
                if *term == *proxy_term
            )
        })
        .collect();
    assert!(
        !providers.is_empty(),
        "the proxy term has a captured binding provider"
    );
    let needed =
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[proxy]).unwrap();
    assert!(
        needed.contains(providers.last().unwrap()),
        "the proxy term binding provider is in the closure"
    );
    let retarget = graph
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            if providers.contains(&index) {
                return None;
            }
            match recipe {
                IntroductionRecipe::Atom { term, .. }
                | IntroductionRecipe::Alias { term, .. }
                | IntroductionRecipe::DefaultEncoding { term, .. } => {
                    matches!(term, CapturedTerm::Original(_))
                        .then_some(*term)
                        .filter(|&term| term != *proxy_term)
                }
                _ => None,
            }
        })
        .expect("another captured original term exists to retarget the provider");
    for &index in &providers {
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[index] {
            IntroductionRecipe::Atom { term, .. }
            | IntroductionRecipe::Alias { term, .. }
            | IntroductionRecipe::DefaultEncoding { term, .. } => {
                *term = retarget;
            }
            _ => unreachable!(),
        }
    }
    assert!(matches!(
        NeededRecords::close_for_test(capture.graph(), &second, &control, &[proxy]),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                crate::engine::retained::ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
}

/// The build polls the check control through the index, the census, the closure and
/// the artifact naming. Stopping the control on the k-th poll aborts the build with
/// that stop for every k up to the total number of polls an unstopped build makes,
/// without revoking the sink.
#[test]
fn replay_build_stops_at_each_poll_up_to_the_unstopped_total() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    // One owner, census and build. A `None` offset leaves the control running; an
    // offset stops it on that build poll. Returns the outcome and the poll count.
    let cycle =
        |offset: Option<usize>| -> (Result<ReplayPlan, RetainedPreparationError>, usize, bool) {
            let owner = checked_sat_owner(&first, &control, &dag);
            let ticks = Rc::new(Cell::new(0usize));
            let threshold = Rc::new(Cell::new(usize::MAX));
            let counter = Rc::clone(&ticks);
            let stop_at = Rc::clone(&threshold);
            let control = CheckControl::with_test_clock(&limits, move || {
                let n = counter.get() + 1;
                counter.set(n);
                if stop_at.get() != usize::MAX && n >= stop_at.get() {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            });
            let (capture, mut solver) = replay_pair(owner, &second, &control);
            let mut census = solver.checked_occurrences(&second).unwrap();
            let base = ticks.get();
            if let Some(offset) = offset {
                threshold.set(base + offset);
            }
            let result = ReplayPlan::build(&capture, &census);
            (
                result,
                ticks.get() - base,
                census.certificate().failure.is_none(),
            )
        };
    let (build, total, _) = cycle(None);
    let ok = build.expect("the unstopped build completes");
    assert!(!ok.records.is_empty(), "the plan is non-trivial");
    eprintln!(
        "PLAN BUILD POLLS total={total} (records={} census polls excluded)",
        ok.records.len(),
    );
    for k in 1..=total {
        let (result, polls, sink_intact) = cycle(Some(k));
        assert_eq!(
            polls, k,
            "stopping on the {k}-th build poll must stop at the {k}-th poll"
        );
        assert!(
            sink_intact,
            "stopping on the {k}-th build poll must not revoke the sink"
        );
        let description = match &result {
            Ok(_) => "the build completed into a plan".to_string(),
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))) => {
                format!("the wrong stop ({reason:?})")
            }
            Err(RetainedPreparationError::Aborted(other)) => format!("the wrong abort ({other:?})"),
            Err(RetainedPreparationError::Rejected(rejection)) => {
                format!("a read-only rejection ({rejection:?})")
            }
        };
        assert!(
            matches!(
                result,
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::TimedOut
                )))
            ),
            "the {k}-th build poll must report TimedOut, got {description}"
        );
    }
}

#[test]
fn replay_plan_reports_a_stop_latched_mid_build_over_ten_thousand_clauses() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let units = 10_000;
    let (mut session, first, control) = prepared_script(&plan_index_units_script(units));
    let dag = Dag::build(&first, &control).unwrap();
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    // Builds the plan with a clock that counts ticks and latches at `stop_at`
    // (None leaves it running). Returns the outcome, the build's poll count,
    // and the poll count spent before the build (the census).
    let build =
        |stop_at: Option<usize>| -> (Result<ReplayPlan, RetainedPreparationError>, usize, usize) {
            let owner = checked_sat_owner(&first, &control, &dag);
            let ticks = Rc::new(Cell::new(0usize));
            let counter = Rc::clone(&ticks);
            let counting = CheckControl::with_test_clock(&limits, move || {
                let n = counter.get() + 1;
                counter.set(n);
                if stop_at.is_some_and(|at| n >= at) {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            });
            let (capture, mut solver) = replay_pair(owner, &second, &counting);
            let census = solver.checked_occurrences(&second).unwrap();
            assert!(
                capture.graph().clauses().len() >= units,
                "the fixture must carry at least ten thousand clauses"
            );
            let base = ticks.get();
            let result = ReplayPlan::build(&capture, &census);
            (result, ticks.get() - base, base)
        };
    let (ok, total, base) = build(None);
    ok.expect("the unstopped build completes");
    let stop_at = base + total / 2;
    let (result, ticks, _) = build(Some(stop_at));
    assert!(
        matches!(
            result,
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                StopReason::TimedOut
            )))
        ),
        "a stop latched mid-build must be reported as that stop"
    );
    assert!(
        ticks <= total / 2 + 1,
        "the stop must be reported within one stride of the latch (ticks={} stop_at={})",
        ticks,
        stop_at
    );
}

#[test]
fn replay_plan_build_clause_loop_poll_is_required_to_observe_the_stop() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let units = 200;
    let (mut session, first, control) = prepared_script(&plan_index_units_script(units));
    let dag = Dag::build(&first, &control).unwrap();
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (probe, mut probe_solver) =
        replay_pair(checked_sat_owner(&first, &control, &dag), &second, &control);
    probe_solver.checked_occurrences(&second).unwrap();
    let intro_count = probe.graph().introductions().len();
    let clause_count = probe.graph().clauses().len();
    let link_count = probe.graph().links().len();
    let event_count = probe.graph().normalizations().len();
    assert_eq!(
        link_count, 0,
        "the fixture must have no links so the link loop never polls: links={link_count}"
    );
    assert_eq!(
        event_count,
        clause_count,
        "one event per clause makes the latch window exclusive to the clause loop's polling: events={event_count} clauses={clause_count}"
    );
    let build = |stop_at: Option<usize>| -> (Result<(), RetainedPreparationError>, usize, usize) {
        let owner = checked_sat_owner(&first, &control, &dag);
        let ticks = Rc::new(Cell::new(0usize));
        let counter = Rc::clone(&ticks);
        let counting = CheckControl::with_test_clock(&limits, move || {
            let n = counter.get() + 1;
            counter.set(n);
            if stop_at.is_some_and(|at| n >= at) {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        let (capture, mut solver) = replay_pair(owner, &second, &counting);
        let census = solver.checked_occurrences(&second).unwrap();
        let base = ticks.get();
        // Isolate the constructor: later lazy-index polls cannot mask a
        // missing poll in the initial clause index.
        let result =
            NeededRecords::new(capture.graph(), census.planning_context().0, &counting).map(|_| ());
        (result, ticks.get() - base, base)
    };
    let (ok, _, _) = build(None);
    ok.expect("the unstopped build completes");
    let (_, _, base) = build(None);
    // The intro loop polls once per introduction, the clause loop once per
    // clause, then the event loop once per event. Latching one poll past the
    // clause loop's last poll means the tick counter only reaches the latch if
    // the clause loop polled every clause row; with the clause loop's poll
    // removed the event polls fall one short of the latch and the build
    // completes instead of stopping.
    let stop_at = base + intro_count + clause_count + 1;
    let (result, ticks, _) = build(Some(stop_at));
    assert!(
        matches!(
            result,
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                StopReason::TimedOut
            )))
        ),
        "a stop latched one poll past the clause loop must be caught: only the clause loop's poll advances the counter to the latch"
    );
    assert_eq!(
        ticks,
        intro_count + clause_count + 1,
        "the stop must surface at the first poll after the clause loop, which exists only if the clause loop polled: ticks={} expected={}",
        ticks,
        intro_count + clause_count + 1
    );
}

// ---------------------------------------------------------------------------
// Frozen reference for per-record clause discovery.
//
// Word-for-word copies of the planner's exact, local, normalization, transient
// and root-consequence tiers, plus the clause-body walk and the projected
// body comparison they call. The planner's per-occurrence answer is held to
// these copies for every planning record of a census.
// ---------------------------------------------------------------------------

use super::super::super::replay_plan::{ClauseDiscovery, ClauseOrigin, NeededRecords};
use super::super::super::structural_capture::{
    CapturedAtom, StructuralCapture, TransientLinkTarget,
};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::certificate::RootNormalizationOutcome;
use crate::engine::sat::retained::{
    CheckedOccurrenceSnapshot, CheckedOccurrenceSource, CheckedRawEmission, CheckedSelectorView,
};

type ReferenceClause = (
    ClauseOrigin,
    ClauseDiscovery,
    Vec<crate::engine::artifact::ArtifactId>,
);
type ReferenceResult<T> = Result<T, RetainedPreparationError>;

#[test]
fn replay_plan_driven_duplicate_root_ordinals_match_the_reference() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (and (or p q) (or q p)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (entries, refusal) = reference_plan_entries(&capture, &census, &control);
    assert_eq!(refusal, None);
    assert!(entries
        .iter()
        .any(|entry| entry.discovery == ClauseDiscovery::Exact && entry.occurrence.is_some()));
    assert_plan_matches_reference(&capture, &census, &control);
    assert!(ReplayPlan::build(&capture, &census).is_ok());
}

fn reference_rejected(reason: ReplayIncompatibility) -> RetainedPreparationError {
    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason))
}

#[derive(Default)]
struct ReferenceCounters {
    exact_clauses: u64,
    local_clauses: u64,
    normalization_events: u64,
    normalization_clauses: u64,
    transient_links: u64,
    root_clauses: u64,
    root_links: u64,
    ancestry_lookups: u64,
    body_walks: u64,
    body_comparisons: u64,
}

/// The binding table the reference reads, built once over every
/// introduction exactly as the planner's index fills its binding map.
fn reference_bindings(
    capture: &StructuralCapture,
    control: &CheckControl,
) -> ReferenceResult<FxHashMap<CapturedTerm, Vec<(usize, Lit)>>> {
    let mut bindings: FxHashMap<CapturedTerm, Vec<(usize, Lit)>> = FxHashMap::default();
    for (record, recipe) in capture.introductions().iter().enumerate() {
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        match recipe {
            IntroductionRecipe::Atom { variable, term } => {
                bindings
                    .entry(*term)
                    .or_default()
                    .push((record, variable.pos()));
            }
            IntroductionRecipe::Alias { term, literal }
            | IntroductionRecipe::DefaultEncoding { term, literal, .. } => {
                bindings.entry(*term).or_default().push((record, *literal));
            }
            _ => {}
        }
    }
    Ok(bindings)
}

fn reference_provider(
    bindings: &FxHashMap<CapturedTerm, Vec<(usize, Lit)>>,
    term: CapturedTerm,
    before: usize,
) -> Option<(usize, Lit)> {
    let entries = bindings.get(&term)?;
    let end = entries.partition_point(|&(index, _)| index < before);
    entries.get(end.checked_sub(1)?).copied()
}

fn reference_body(
    capture: &StructuralCapture,
    bindings: &FxHashMap<CapturedTerm, Vec<(usize, Lit)>>,
    stats: &mut ReferenceCounters,
    origin: ClauseOrigin,
) -> ReferenceResult<Vec<Lit>> {
    stats.body_walks += 1;
    let recipe = capture
        .introductions()
        .get(origin.record)
        .ok_or_else(|| reference_rejected(ReplayIncompatibility::MissingRecipe))?;
    let logical = match recipe {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            return clauses
                .get(origin.ordinal as usize)
                .map(|clause| clause.to_vec())
                .ok_or_else(|| reference_rejected(ReplayIncompatibility::InvalidRecipe))
        }
        IntroductionRecipe::ImpliedEquality { clause, .. } if origin.ordinal == 0 => {
            return Ok(clause.to_vec())
        }
        IntroductionRecipe::Orbit(orbit) if origin.ordinal == 0 => &orbit.clause,
        IntroductionRecipe::Theory(theory) if origin.ordinal == 0 => &theory.clause,
        IntroductionRecipe::TrustedLearned { clause, .. } if origin.ordinal == 0 => clause,
        _ => return Err(reference_rejected(ReplayIncompatibility::InvalidRecipe)),
    };
    logical
        .iter()
        .map(|literal| {
            let positive = match literal.atom {
                CapturedAtom::SatVariable(variable) => variable.pos(),
                CapturedAtom::Term(term) => reference_provider(bindings, term, origin.record)
                    .map(|(_, literal)| literal)
                    .ok_or_else(|| reference_rejected(ReplayIncompatibility::MissingRecipe))?,
            };
            Ok(if literal.positive {
                positive
            } else {
                !positive
            })
        })
        .collect()
}

fn reference_same_body(
    left: &[Lit],
    right: &[Lit],
    view: &CheckedSelectorView,
    stats: &mut ReferenceCounters,
) -> ReferenceResult<bool> {
    stats.body_comparisons += 1;
    let project = |body: &[Lit]| -> ReferenceResult<FxHashSet<Lit>> {
        body.iter()
            .filter_map(|&literal| {
                if !view.is_selector(literal.var()) {
                    Some(Ok(literal))
                } else if literal.is_negated() {
                    None
                } else {
                    Some(Err(reference_rejected(
                        ReplayIncompatibility::MissingRecipe,
                    )))
                }
            })
            .collect()
    };
    Ok(project(left)? == project(right)?)
}

fn reference_unique_candidate(
    found: &mut Option<ReferenceClause>,
    next: ReferenceClause,
) -> ReferenceResult<()> {
    if found.as_ref().is_some_and(|previous| previous.0 != next.0) {
        return Err(reference_rejected(ReplayIncompatibility::InvalidRecipe));
    }
    if found.is_none() {
        *found = Some(next);
    }
    Ok(())
}

fn reference_resolve(
    capture: &StructuralCapture,
    control: &CheckControl,
    bindings: &FxHashMap<CapturedTerm, Vec<(usize, Lit)>>,
    source: CheckedOccurrenceSource,
    emission: &CheckedRawEmission,
    view: &CheckedSelectorView,
    stats: &mut ReferenceCounters,
) -> ReferenceResult<Option<ReferenceClause>> {
    let poll = || {
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
    };
    let artifact = emission.artifact();
    let local = artifact.is_local();
    let mut found: Option<ReferenceClause> = None;
    for exact in [true, false] {
        if !exact && !local {
            break;
        }
        for clause in capture.clauses() {
            poll()?;
            if exact {
                stats.exact_clauses += 1;
            } else {
                stats.local_clauses += 1;
            }
            let linked = if exact {
                clause.artifact == artifact
            } else {
                clause.artifact.is_local() || Some(clause.artifact) == capture.local_context()
            };
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            if linked
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    emission.semantic(),
                    view,
                    stats,
                )?
            {
                let equivalent_root = found.as_ref().is_some_and(|(previous, _, artifacts)| {
                    if previous.record != origin.record || artifacts.as_slice() != [clause.artifact]
                    {
                        return false;
                    }
                    let Some(IntroductionRecipe::Root { clauses, .. }) =
                        capture.introductions().get(origin.record)
                    else {
                        return false;
                    };
                    let (Some(left), Some(right)) = (
                        clauses.get(previous.ordinal as usize),
                        clauses.get(origin.ordinal as usize),
                    ) else {
                        return false;
                    };
                    let mut left = left.to_vec();
                    let mut right = right.to_vec();
                    left.sort_unstable();
                    right.sort_unstable();
                    left == right
                });
                if equivalent_root {
                    continue;
                }
                reference_unique_candidate(
                    &mut found,
                    (
                        origin,
                        if exact {
                            ClauseDiscovery::Exact
                        } else {
                            ClauseDiscovery::Local
                        },
                        vec![clause.artifact],
                    ),
                )?;
            }
        }
        if found.is_some() {
            return Ok(found);
        }
    }
    for event in capture.normalizations() {
        poll()?;
        stats.normalization_events += 1;
        let linked = matches!(
            event.outcome,
            RootNormalizationOutcome::Simplified(id) if id == artifact
        ) || local
            && (event.source_artifact.is_local()
                || Some(event.source_artifact) == capture.local_context());
        if !linked || !reference_same_body(&event.output, emission.raw(), view, stats)? {
            continue;
        }
        for clause in capture.clauses() {
            poll()?;
            stats.normalization_clauses += 1;
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            if clause.artifact == event.source_artifact
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    &event.source,
                    view,
                    stats,
                )?
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    emission.semantic(),
                    view,
                    stats,
                )?
            {
                let mut artifacts = vec![event.source_artifact, artifact];
                artifacts.extend(event.reasons.iter().map(|&(_, artifact)| artifact));
                reference_unique_candidate(
                    &mut found,
                    (origin, ClauseDiscovery::Normalization, artifacts),
                )?;
            }
        }
    }
    if found.is_some() {
        return Ok(found);
    }
    let mut candidates = Vec::new();
    let mut refusal = None;
    for (position, link) in capture.links().iter().enumerate() {
        poll()?;
        stats.transient_links += 1;
        let candidate = (|| {
            let target = match &link.target {
                TransientLinkTarget::Clause(clause) => clause.as_ref(),
                TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
            };
            let origin = ClauseOrigin {
                record: link.record,
                ordinal: 0,
            };
            if link.artifact == artifact
                && reference_same_body(target, emission.raw(), view, stats)?
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    emission.semantic(),
                    view,
                    stats,
                )?
            {
                Ok(Some((
                    origin,
                    canonical_clause(target),
                    matches!(link.target, TransientLinkTarget::RootUnit(_)),
                )))
            } else {
                Ok(None)
            }
        })();
        match candidate {
            Ok(Some(candidate)) => candidates.push((position, candidate)),
            Ok(None) => {}
            Err(error) => {
                refusal.get_or_insert((position, error));
            }
        }
    }
    let theory_present = candidates.iter().any(|(_, (origin, _, _))| {
        matches!(
            capture.introductions()[origin.record],
            IntroductionRecipe::Theory(_)
        )
    });
    let theory_before_refusal = candidates.iter().any(|(position, (origin, _, _))| {
        refusal.as_ref().is_none_or(|(limit, _)| position < limit)
            && matches!(
                capture.introductions()[origin.record],
                IntroductionRecipe::Theory(_)
            )
    });
    let mut ambiguity = None;
    if let Some((_, (first, body, root_unit))) = candidates.first() {
        let scope = |origin: ClauseOrigin| match &capture.introductions()[origin.record] {
            IntroductionRecipe::Theory(theory) => theory.scope,
            IntroductionRecipe::TrustedLearned { scope, .. } => *scope,
            _ => None,
        };
        for (position, (origin, target, kind)) in &candidates {
            let compatible_kind = matches!(
                (
                    &capture.introductions()[first.record],
                    &capture.introductions()[origin.record]
                ),
                (IntroductionRecipe::Theory(_), IntroductionRecipe::Theory(_))
                    | (
                        IntroductionRecipe::Theory(_),
                        IntroductionRecipe::TrustedLearned { .. }
                    )
                    | (
                        IntroductionRecipe::TrustedLearned { .. },
                        IntroductionRecipe::Theory(_)
                    )
                    | (
                        IntroductionRecipe::TrustedLearned { .. },
                        IntroductionRecipe::TrustedLearned { .. }
                    )
            );
            if body != target
                || root_unit != kind
                || scope(*first) != scope(*origin)
                || first != origin && (!compatible_kind || !theory_before_refusal)
            {
                ambiguity.get_or_insert(*position);
            }
        }
    }
    if let Some((position, error)) = refusal {
        if ambiguity.is_none_or(|candidate| position < candidate) {
            return Err(error);
        }
    }
    if ambiguity.is_some() {
        return Err(reference_rejected(ReplayIncompatibility::InvalidRecipe));
    }
    let selected = candidates
        .iter()
        .filter(|(_, (origin, _, _))| {
            !theory_present
                || matches!(
                    capture.introductions()[origin.record],
                    IntroductionRecipe::Theory(_)
                )
        })
        .min_by_key(|(_, (origin, _, _))| origin.record);
    if let Some((_, (origin, _, _))) = selected {
        return Ok(Some((*origin, ClauseDiscovery::Transient, vec![artifact])));
    }
    if matches!(
        source,
        CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
    ) {
        for clause in capture.clauses() {
            poll()?;
            stats.root_clauses += 1;
            let lineage = if clause.artifact.is_local() {
                true
            } else {
                stats.ancestry_lookups += 1;
                emission.ancestry_contains(clause.artifact)
            };
            let origin = ClauseOrigin {
                record: clause.record,
                ordinal: clause.ordinal,
            };
            if lineage
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    emission.semantic(),
                    view,
                    stats,
                )?
            {
                reference_unique_candidate(
                    &mut found,
                    (
                        origin,
                        ClauseDiscovery::RootConsequence,
                        vec![clause.artifact],
                    ),
                )?;
            }
        }
        for link in capture.links() {
            poll()?;
            stats.root_links += 1;
            stats.ancestry_lookups += 1;
            let origin = ClauseOrigin {
                record: link.record,
                ordinal: 0,
            };
            if emission.ancestry_contains(link.artifact)
                && reference_same_body(
                    &reference_body(capture, bindings, stats, origin)?,
                    emission.semantic(),
                    view,
                    stats,
                )?
            {
                reference_unique_candidate(
                    &mut found,
                    (
                        origin,
                        ClauseDiscovery::RootConsequence,
                        vec![link.artifact],
                    ),
                )?;
            }
        }
    }
    Ok(found)
}

struct ReferencePlanEntry {
    occurrence: Option<ClauseOrigin>,
    discovery: ClauseDiscovery,
}

fn reference_plan_entries(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> (Vec<ReferencePlanEntry>, Option<RetainedPreparationError>) {
    let (snapshot, _, _, view) = census.planning_context();
    let bindings = reference_bindings(capture.graph(), control)
        .expect("the frozen reference reads every introduction");
    let mut entries = Vec::with_capacity(census.len());
    let mut refusal = None;
    for (index, (source, emission, administrative)) in census.planning_records().enumerate() {
        if administrative {
            entries.push(ReferencePlanEntry {
                occurrence: None,
                discovery: ClauseDiscovery::Administrative,
            });
            continue;
        }
        let mut stats = ReferenceCounters::default();
        let reference = reference_resolve(
            capture.graph(),
            control,
            &bindings,
            source,
            emission,
            view,
            &mut stats,
        );
        let actual = NeededRecords::resolve_for_test(
            capture.graph(),
            snapshot,
            control,
            source,
            emission,
            view,
        );
        assert_eq!(
            actual, reference,
            "record {index} resolves differently from the frozen reference"
        );
        match reference {
            Ok(Some((origin, discovery, _))) => {
                entries.push(ReferencePlanEntry {
                    occurrence: Some(origin),
                    discovery,
                });
            }
            Ok(None) => {
                refusal = Some(reference_rejected(ReplayIncompatibility::MissingRecipe));
                break;
            }
            Err(error) => {
                refusal = Some(error);
                break;
            }
        }
    }
    (entries, refusal)
}

fn assert_plan_matches_reference(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> Vec<ReferencePlanEntry> {
    let (entries, refusal) = reference_plan_entries(capture, census, control);
    match ReplayPlan::build(capture, census) {
        Ok(plan) => {
            assert!(
                refusal.is_none(),
                "build accepted a record the frozen reference refuses"
            );
            assert_eq!(plan.occurrences.len(), census.len());
            for (index, entry) in entries.iter().enumerate() {
                assert_eq!(
                    plan.occurrences[index], entry.occurrence,
                    "record {index} occurrence diverges from the frozen reference"
                );
                assert_eq!(
                    plan.discoveries[index], entry.discovery,
                    "record {index} discovery diverges from the frozen reference"
                );
            }
        }
        Err(error) => assert_eq!(
            error,
            refusal.expect("the frozen reference found no refusal for a failed build"),
            "the build refusal diverges from the frozen reference"
        ),
    }
    entries
}

fn plan_index_count_entries(entries: &[ReferencePlanEntry]) -> [usize; 6] {
    let mut counts = [0usize; 6];
    for entry in entries {
        let index = match entry.discovery {
            ClauseDiscovery::Exact => 0,
            ClauseDiscovery::Local => 1,
            ClauseDiscovery::Normalization => 2,
            ClauseDiscovery::Transient => 3,
            ClauseDiscovery::RootConsequence => 4,
            ClauseDiscovery::Administrative => 5,
        };
        counts[index] += 1;
    }
    counts
}

fn plan_index_record(
    name: &str,
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
    counts: &mut [usize; 6],
) {
    let (all_occurrences, all_counts) =
        assert_every_fixture_occurrence_matches_reference(capture, census, control);
    eprintln!("PLAN-ALL-ORACLE {name}: occurrences={all_occurrences} counts={all_counts:?} disagreements=0");
    let entries = assert_plan_matches_reference(capture, census, control);
    let class = plan_index_count_entries(&entries);
    for (index, &count) in class.iter().enumerate() {
        counts[index] += count;
    }
    eprintln!(
        "PLAN-ORACLE {name}: occurrences={} records={} clauses={} events={} links={} exact={} local={} normalization={} transient={} root={} administrative={}",
        census.len(),
        capture.graph().introductions().len(),
        capture.graph().clauses().len(),
        capture.graph().normalizations().len(),
        capture.graph().links().len(),
        class[0],
        class[1],
        class[2],
        class[3],
        class[4],
        class[5]
    );
}

#[test]
fn replay_plan_discovery_matches_the_frozen_reference_over_every_fixture() {
    let mut counts = [0usize; 6];

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(push 1)(assert p)(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("omits_popped", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p))");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record(
            "combined_assuming",
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("combined_pop", &capture, &census, &control, &mut counts);
    }

    for (index, script) in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert true)(assert p)(assert p)(assert (xor (not p) q r))(assert (or p (not p)))(assert (or p (not p)))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (and p q) r))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (or (= a b c) p))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (or (distinct a b c) p))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and (or p q) (or p q)) r))(check-sat)",
    ]
    .iter()
    .enumerate()
    {
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record(&format!("folded_parents[{index}]"), &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let (owner, _, _, _) = explained_after_deletion(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record(
            "deleted_antecedents",
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("xor_first", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) q r))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("or_not_p_q_r", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (distinct a b c))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("distinct_abc", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_search_owner(&first, &control, &dag, false);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record(
            "persistent_theory",
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("or_p_q_r", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(push 1)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_search_owner(&first, &control, &dag, false);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("nested_theory", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("unit_p", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = {
            let mut encoder = capture_encoder(&first, &control, &dag);
            assert!(encoder.assert_implied_equalities().unwrap() > 0);
            encoder.bind_certificate_nodes();
            let mut assumptions = encoder.solver.certificate.activation_prefix();
            assumptions.extend(encoder.assumption_lits());
            assert!(matches!(
                encoder.solver.solve(&assumptions, &mut || false),
                SolveResult::Sat
            ));
            let true_lit = encoder.true_lit;
            RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
        };
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record(
            "scoped_assumption",
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    {
        let body = super::super::super::tests::cases::SYMMETRY_CASES[0].1;
        let (mut session, first, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = orbit_capture(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("orbit_symmetry", &capture, &census, &control, &mut counts);
    }

    {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const f V)(declare-const y V)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (distinct d e f))(assert (or (= y d) (= y e) (= y f)))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = orbit_capture(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        plan_index_record("orbit_rebind", &capture, &census, &control, &mut counts);
    }

    for damage in 0..3 {
        let (mut session, first, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let before = ReplayPlan::build(&capture, &census).unwrap();
        let ordinal = census
            .planning_records()
            .position(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Unit { .. }))
            .unwrap();
        let origin = before.occurrences[ordinal].unwrap();
        let (_source, emission, _) = census.planning_records().nth(ordinal).unwrap();
        let artifact = emission.artifact();
        assert!(!artifact.is_local());
        let first_clause = capture
            .graph()
            .clauses()
            .iter()
            .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
            .unwrap();
        let second_clause = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .find_map(|(i, clause)| {
                matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::Root { .. }
                )
                .then_some((i, clause.record, clause.ordinal, clause.artifact))
            })
            .unwrap();
        assert_ne!(origin.record, second_clause.1);
        assert!(!emission.ancestry_contains(second_clause.3));
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[second_clause.1] {
            IntroductionRecipe::Root { clauses, .. } => {
                clauses[second_clause.2 as usize] = emission.semantic().into()
            }
            _ => unreachable!(),
        }
        let first_artifact = match damage {
            0 => second_clause.3,
            1 => ArtifactId::LOCAL,
            2 => artifact,
            _ => unreachable!(),
        };
        let second_artifact = if damage == 2 {
            artifact
        } else {
            ArtifactId::LOCAL
        };
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(first_clause, first_artifact);
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(second_clause.0, second_artifact);
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
        let (_, _, _, view) = census.planning_context();
        capture.validate(view.transaction()).unwrap();
        plan_index_record(
            &format!("root_fallback_damage{damage}"),
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let before = ReplayPlan::build(&capture, &census).unwrap();
        let ordinal = before
            .discoveries
            .iter()
            .position(|discovery| *discovery == ClauseDiscovery::Local)
            .unwrap();
        let origin = before.occurrences[ordinal].unwrap();
        let body = match &capture.graph().introductions()[origin.record] {
            IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                clauses[origin.ordinal as usize].clone()
            }
            other => panic!("local default gate expected: {other:?}"),
        };
        let donor = capture
            .graph()
            .clauses()
            .iter()
            .find(|clause| {
                clause.record != origin.record
                    && matches!(
                        capture.graph().introductions()[clause.record],
                        IntroductionRecipe::DefaultEncoding { .. }
                    )
                    && Some(clause.artifact) == capture.graph().local_context()
            })
            .map(|clause| (clause.record, clause.ordinal))
            .expect("another real local default encoding");
        match &mut capture.graph_mut_for_test().introductions_mut_for_test()[donor.0] {
            IntroductionRecipe::DefaultEncoding { clauses, .. } => clauses[donor.1 as usize] = body,
            _ => unreachable!(),
        }
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
        plan_index_record(
            "two_local_body_equal",
            &capture,
            &census,
            &control,
            &mut counts,
        );
    }

    eprintln!(
        "PLAN-ORACLE totals: occurrences-covered fixtures exact={} local={} normalization={} transient={} root={} administrative={}",
        counts[0], counts[1], counts[2], counts[3], counts[4], counts[5]
    );
    assert!(
        counts.iter().sum::<usize>() > 0,
        "no planning record was checked"
    );
    assert!(counts[0] > 0, "no fixture resolves by Exact");
    assert!(counts[1] > 0, "no fixture resolves by Local");
    assert!(counts[3] > 0, "no fixture resolves by Transient");
}

fn plan_index_units_script(units: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)");
    for index in 0..units {
        script.push_str(&format!("(declare-const u{index} Bool)"));
    }
    for index in 0..units {
        script.push_str(&format!("(assert u{index})"));
    }
    script.push_str("(check-sat)");
    script
}

#[test]
#[ignore]
fn replay_plan_build_curve_measures_plan_construction_alone() {
    let units: usize = match std::env::var("PLAN_INDEX_UNITS")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        Some(units) => units,
        None => {
            eprintln!("PLAN-CURVE skip: PLAN_INDEX_UNITS unset");
            return;
        }
    };
    let builds: usize = std::env::var("PLAN_INDEX_BUILDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(5);
    let (mut session, first, control) = prepared_script(&plan_index_units_script(units));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    eprintln!(
        "PLAN-CURVE units={units} occurrences={} records={} clauses={} events={} links={}",
        census.len(),
        graph.introductions().len(),
        graph.clauses().len(),
        graph.normalizations().len(),
        graph.links().len()
    );
    if std::env::var("PLAN_INDEX_COUNT").is_ok() {
        let (_, _, _, view) = census.planning_context();
        let bindings =
            reference_bindings(graph, &control).expect("the frozen reference index builds");
        let mut stats = ReferenceCounters::default();
        let mut resolutions = 0usize;
        let mut administrative = 0usize;
        let start = std::time::Instant::now();
        for (source, emission, is_administrative) in census.planning_records() {
            if is_administrative {
                administrative += 1;
                continue;
            }
            reference_resolve(
                graph, &control, &bindings, source, emission, view, &mut stats,
            )
            .expect("the frozen reference resolves every survivor");
            resolutions += 1;
        }
        eprintln!(
            "PLAN-STATS discovery_ns={} resolutions={} administrative={}",
            start.elapsed().as_nanos(),
            resolutions,
            administrative
        );
        eprintln!(
            "PLAN-STATS exact_clauses={} local_clauses={} normalization_events={} normalization_clauses={} transient_links={} root_clauses={} root_links={} ancestry_lookups={} body_walks={} body_comparisons={}",
            stats.exact_clauses,
            stats.local_clauses,
            stats.normalization_events,
            stats.normalization_clauses,
            stats.transient_links,
            stats.root_clauses,
            stats.root_links,
            stats.ancestry_lookups,
            stats.body_walks,
            stats.body_comparisons
        );
    }
    let mut samples = Vec::new();
    for _ in 0..builds {
        let start = std::time::Instant::now();
        ReplayPlan::build(&capture, &census).expect("the unit plan builds");
        samples.push(start.elapsed().as_nanos());
    }
    samples.sort_unstable();
    eprintln!(
        "PLAN-MEDIAN builds={builds} median_ns={}",
        samples[samples.len() / 2]
    );
    for (index, &nanos) in samples.iter().enumerate() {
        eprintln!("PLAN-SAMPLE {index} {nanos}");
    }
}

#[test]
#[ignore]
fn replay_plan_local_shape_curve_measures_local_resolution() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let units: usize = match std::env::var("PLAN_ORDER_UNITS")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        Some(units) => units,
        None => {
            eprintln!("PLAN-SHAPE skip: PLAN_ORDER_UNITS unset");
            return;
        }
    };
    // Two-check script: theory assertions mentioning p plus a check under
    // the assumption p, then a second check under the same assumption so
    // the replay re-derives every unit's clause under p. Each unit
    // assertion then yields local-tier resolution work at scale.
    let mut script = String::from("(set-logic QF_UF)(declare-sort U 0)(declare-const p Bool)");
    for index in 0..units {
        script.push_str(&format!(
            "(declare-const a{index} U)(declare-const b{index} U)(declare-const q{index} Bool)"
        ));
    }
    for index in 0..units {
        script.push_str(&format!(
            "(assert (or (and (= a{index} b{index}) p) (and (= a{index} b{index}) q{index})))"
        ));
    }
    script.push_str("(check-sat-assuming (p))");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(300_000)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        Duration::ZERO
    });
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    let local_occurrences: Vec<_> = census
        .planning_records()
        .filter(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .collect();
    let verify = std::env::var("PLAN_ORDER_VERIFY")
        .map(|value| value != "0")
        .unwrap_or(true);
    let (before, local_clause_visits, all_count): (usize, usize, usize) = if verify {
        let bindings = reference_bindings(graph, &control).expect("the reference bindings build");
        let (_, _, _, view) = census.planning_context();
        for (source, emission, _) in local_occurrences.iter() {
            let reference = reference_resolve(
                graph,
                &control,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            );
            assert!(
                matches!(reference, Ok(Some((_, ClauseDiscovery::Local, _)))),
                "a local occurrence must resolve through the local tier: {reference:?}"
            );
        }
        let all_occurrences: Vec<_> = census
            .planning_records()
            .filter(|(_, _, administrative)| !administrative)
            .collect();
        let mut local_clause_visits = 0usize;
        let before_base = ticks.get();
        for (source, emission, _) in all_occurrences.iter() {
            let reference = reference_resolve(
                graph,
                &counting,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            )
            .expect("the frozen reference resolves the occurrence");
            let resolved = reference.expect("the frozen reference resolves every occurrence");
            if matches!(resolved, (_, ClauseDiscovery::Local, _)) {
                local_clause_visits += 1;
            }
        }
        let before = ticks.get() - before_base;
        assert!(
            local_clause_visits * 2 >= all_occurrences.len(),
            "the second check must resolve mostly through the local tier: {local_clause_visits} of {} occurrences",
            all_occurrences.len()
        );
        (before, local_clause_visits, all_occurrences.len())
    } else {
        (0, 0, 0)
    };
    let builds: usize = std::env::var("PLAN_ORDER_BUILDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1);
    let mut samples = Vec::new();
    let after_base = ticks.get();
    for _ in 0..builds {
        let start = std::time::Instant::now();
        ReplayPlan::build(&capture, &census).expect("the plan builds");
        samples.push(start.elapsed().as_nanos());
    }
    samples.sort_unstable();
    let after = ticks.get() - after_base;
    let (after_per_build, median_ns) = if builds > 0 {
        (after / builds, samples[samples.len() / 2])
    } else {
        (0, 0)
    };
    eprintln!(
        "PLAN-SHAPE units={units} clauses={} occurrences={} local_occ={} local_resolved={} local_fraction={} before_ticks={} after_ticks_per_build={} median_ns={}",
        graph.clauses().len(),
        census.len(),
        local_occurrences.len(),
        local_clause_visits,
        if all_count > 0 { local_clause_visits as f64 / all_count as f64 } else { 0.0 },
        before,
        after_per_build,
        median_ns
    );
}

#[test]
#[ignore]
fn replay_plan_single_artifact_shape_curve() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let units: usize = match std::env::var("PLAN_SHAPE_UNITS")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        Some(units) => units,
        None => {
            eprintln!("PLAN-SHAPE skip: PLAN_SHAPE_UNITS unset");
            return;
        }
    };
    let builds: usize = std::env::var("PLAN_SHAPE_BUILDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1);
    let verify = std::env::var("PLAN_SHAPE_VERIFY")
        .map(|value| value != "0")
        .unwrap_or(true);
    // Every captured clause lives under one assertion artifact: a single
    // conjunction of `units` distinct atoms. The replay's occurrences all
    // share that artifact, so the exact tier does the resolution work.
    let mut script = String::from("(set-logic QF_UF)");
    for index in 0..units {
        script.push_str(&format!("(declare-const u{index} Bool)"));
    }
    let mut conjuncts = String::new();
    for index in 0..units {
        if index > 0 {
            conjuncts.push(' ');
        }
        conjuncts.push_str(&format!("u{index}"));
    }
    script.push_str(&format!("(assert (and {conjuncts}))(check-sat)"));
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(300_000)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        Duration::ZERO
    });
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    let records: Vec<_> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .collect();
    let (single_artifact, exact_resolved) = if verify {
        let bindings = reference_bindings(graph, &control).expect("the reference bindings build");
        let (_, _, _, view) = census.planning_context();
        let mut artifact = None;
        let mut exact_resolved = 0usize;
        for (source, emission, _) in &records {
            if artifact.is_none() {
                artifact = Some(emission.artifact());
            }
            let reference = reference_resolve(
                graph,
                &control,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            )
            .expect("the frozen reference resolves the occurrence");
            if matches!(reference, Some((_, ClauseDiscovery::Exact, _))) {
                exact_resolved += 1;
            }
        }
        let single_artifact = records
            .iter()
            .all(|(_, emission, _)| Some(emission.artifact()) == artifact);
        assert!(
            single_artifact,
            "every occurrence must share one artifact: {artifact:?}"
        );
        assert!(
            exact_resolved * 2 >= records.len(),
            "most occurrences must resolve through the exact tier: {exact_resolved} of {}",
            records.len()
        );
        (single_artifact, exact_resolved)
    } else {
        (true, 0)
    };
    let base = ticks.get();
    let mut samples = Vec::new();
    for _ in 0..builds {
        let start = std::time::Instant::now();
        ReplayPlan::build(&capture, &census).expect("the plan builds");
        samples.push(start.elapsed().as_nanos());
    }
    samples.sort_unstable();
    let build_ticks = ticks.get() - base;
    let (per_build, median_ns) = if builds > 0 {
        (build_ticks / builds, samples[samples.len() / 2])
    } else {
        (0, 0)
    };
    eprintln!(
        "PLAN-SHAPE shape=single_artifact units={units} clauses={} occurrences={} single_artifact={} exact_resolved={} builds={builds} ticks_per_build={per_build} median_ns={median_ns}",
        graph.clauses().len(),
        records.len(),
        single_artifact,
        exact_resolved
    );
}

#[test]
#[ignore]
fn replay_plan_xor_shape_curve() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let units: usize = match std::env::var("PLAN_SHAPE_UNITS")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        Some(units) => units,
        None => {
            eprintln!("PLAN-SHAPE skip: PLAN_SHAPE_UNITS unset");
            return;
        }
    };
    let builds: usize = std::env::var("PLAN_SHAPE_BUILDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1);
    let verify = std::env::var("PLAN_SHAPE_VERIFY")
        .map(|value| value != "0")
        .unwrap_or(true);
    // `units` xor triples; each triple's Unit and Reason occurrences
    // resolve through the exact and local tiers (per-artifact clause
    // vectors), and none reaches the root-consequence fallback, which
    // scans the whole capture per occurrence.
    let mut script = String::from("(set-logic QF_UF)");
    for index in 0..units {
        script.push_str(&format!(
            "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)"
        ));
        script.push_str(&format!("(assert (xor (not p{index}) q{index} r{index}))"));
    }
    script.push_str("(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(300_000)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        Duration::ZERO
    });
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    let records: Vec<_> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .collect();
    let (unit_reason_resolved, root_reached) = if verify {
        let bindings = reference_bindings(graph, &control).expect("the reference bindings build");
        let (_, _, _, view) = census.planning_context();
        let mut unit_reason_resolved = 0usize;
        let mut root_reached = 0usize;
        for (source, emission, _) in &records {
            let reference = reference_resolve(
                graph,
                &control,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            )
            .expect("the frozen reference resolves the occurrence");
            if matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
                    | crate::engine::sat::retained::CheckedOccurrenceSource::Reason { .. }
            ) {
                unit_reason_resolved += 1;
            }
            if matches!(reference, Some((_, ClauseDiscovery::RootConsequence, _))) {
                root_reached += 1;
            }
        }
        assert!(
            unit_reason_resolved * 2 >= records.len(),
            "most occurrences must be Unit/Reason: {unit_reason_resolved} of {}",
            records.len()
        );
        assert!(
            root_reached == 0,
            "the root-consequence fallback must never be reached: {root_reached} reached it"
        );
        (unit_reason_resolved, root_reached)
    } else {
        (0, 0)
    };
    let base = ticks.get();
    let mut samples = Vec::new();
    for _ in 0..builds {
        let start = std::time::Instant::now();
        ReplayPlan::build(&capture, &census).expect("the plan builds");
        samples.push(start.elapsed().as_nanos());
    }
    samples.sort_unstable();
    let build_ticks = ticks.get() - base;
    let (per_build, median_ns) = if builds > 0 {
        (build_ticks / builds, samples[samples.len() / 2])
    } else {
        (0, 0)
    };
    eprintln!(
        "PLAN-SHAPE shape=xor units={units} clauses={} occurrences={} unit_reason_resolved={unit_reason_resolved} root_reached={root_reached} builds={builds} ticks_per_build={per_build} median_ns={median_ns}",
        graph.clauses().len(),
        records.len()
    );
}

#[test]
#[ignore]
fn replay_plan_root_norm_transient_shape_curve() {
    let shape = std::env::var("PLAN_CURVE_SHAPE").unwrap_or_default();
    let units: usize = match std::env::var("PLAN_CURVE_UNITS")
        .ok()
        .and_then(|value| value.parse().ok())
    {
        Some(units) if units > 0 => units,
        _ => {
            eprintln!("PLAN-SHAPE skip: PLAN_CURVE_UNITS unset or zero");
            return;
        }
    };
    let builds: usize = std::env::var("PLAN_CURVE_BUILDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(3);
    measure_shape_curve(&shape, units, builds);
}

/// Builds the shape's capture, retargets so the target tier is exercised,
/// asserts the per-tier counts through the frozen reference, and times the
/// frozen reference (BEFORE) against the indexed `ReplayPlan::build`
/// (AFTER) on the same capture and occurrences in the same process.
fn measure_shape_curve(shape: &str, units: usize, builds: usize) {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    match shape {
        "root" => {
            // Unit assertions grow the distinct exact bodies. Only physical
            // Unit and Reason occurrences can enter root-consequence discovery.
            let mut script = String::from("(set-logic QF_UF)");
            for index in 0..units {
                script.push_str(&format!("(declare-const u{index} Bool)(assert u{index})"));
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_sat_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let census = solver.checked_occurrences(&second).unwrap();
            let expected = census
                .planning_records()
                .filter(|(source, _, administrative)| {
                    !administrative
                        && matches!(
                            source,
                            CheckedOccurrenceSource::Unit { .. }
                                | CheckedOccurrenceSource::Reason { .. }
                        )
                })
                .count();
            let unit_artifacts: FxHashSet<_> = census
                .planning_records()
                .filter(|(source, _, administrative)| {
                    !administrative
                        && matches!(
                            source,
                            CheckedOccurrenceSource::Unit { .. }
                                | CheckedOccurrenceSource::Reason { .. }
                        )
                })
                .map(|(_, emission, _)| emission.artifact())
                .collect();
            let unit_rows: Vec<_> = capture
                .graph()
                .clauses()
                .iter()
                .enumerate()
                .filter(|(_, clause)| unit_artifacts.contains(&clause.artifact))
                .map(|(index, _)| index)
                .collect();
            for index in unit_rows {
                capture
                    .graph_mut_for_test()
                    .set_clause_artifact_to(index, ArtifactId::LOCAL);
            }
            for event in capture.graph_mut_for_test().normalizations_mut_for_test() {
                event.outcome = RootNormalizationOutcome::Tautology;
            }
            if let Ok(count) = std::env::var("PLAN_CURVE_CLAUSES") {
                capture
                    .graph_mut_for_test()
                    .pad_clauses_for_test(count.parse().unwrap());
            }
            capture.reseal_counts_for_test();
            measure_one(
                "root",
                &capture,
                &census,
                &control,
                ClauseDiscovery::RootConsequence,
                expected,
                CurveSampling { units, builds },
            );
        }
        "norm" => {
            // N xor triples; each yields local Long occurrences that the
            // local tier resolves. Move every such row to one shared
            // source artifact and point a matching natural event at it,
            // so each resolves through the normalization tier instead.
            let mut script = String::from("(set-logic QF_UF)");
            for index in 0..units {
                script.push_str(&format!(
                    "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)"
                ));
                script.push_str(&format!("(assert (xor (not p{index}) q{index} r{index}))"));
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_sat_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let metadata = ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_snapshot(
                    second.assertions().iter().map(|assertion| assertion.id),
                    &second,
                )
                .unwrap(),
                ValidityContext::Local,
            )
            .unwrap();
            let source = solver.admit_replay_artifact_for_test(&second, &metadata);
            let census = solver.checked_occurrences(&second).unwrap();
            let before = ReplayPlan::build(&capture, &census).unwrap();
            let local_longs: Vec<usize> = census
                .planning_records()
                .enumerate()
                .filter(|(_, (source, emission, administrative))| {
                    !administrative
                        && emission.artifact().is_local()
                        && matches!(source, CheckedOccurrenceSource::Long { .. })
                })
                .map(|(index, _)| index)
                .collect();
            assert!(
                !local_longs.is_empty(),
                "the norm shape must have local Long occurrences"
            );
            let mut clause_by_origin: std::collections::HashMap<(usize, usize), usize> =
                std::collections::HashMap::new();
            for (index, clause) in capture.graph().clauses().iter().enumerate() {
                clause_by_origin.insert((clause.record, clause.ordinal as usize), index);
            }
            let mut work: Vec<(usize, Vec<crate::engine::lit::Lit>)> = Vec::new();
            for index in &local_longs {
                let origin = before.occurrences[*index].expect("local Long has an origin");
                let body = match &capture.graph().introductions()[origin.record] {
                    IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                        clauses[origin.ordinal as usize].to_vec()
                    }
                    other => panic!("local gate expected: {other:?}"),
                };
                let clause_index = clause_by_origin
                    .get(&(origin.record, origin.ordinal as usize))
                    .copied()
                    .expect("the local Long row is captured");
                work.push((clause_index, body));
            }
            for (clause_index, _) in &work {
                capture
                    .graph_mut_for_test()
                    .set_clause_artifact_to(*clause_index, source);
            }
            // Map each distinct event source body to its index once, so the
            // rewire is O(events), not O(Local Longs x events).
            let mut event_by_body: std::collections::HashMap<
                Vec<crate::engine::lit::Lit>,
                Vec<usize>,
            > = std::collections::HashMap::new();
            for (index, event) in capture.graph().normalizations().iter().enumerate() {
                let mut key = event.source.to_vec();
                key.sort_unstable();
                event_by_body.entry(key).or_default().push(index);
            }
            let events_mut = capture.graph_mut_for_test().normalizations_mut_for_test();
            for (_, body) in &work {
                let mut key = body.clone();
                key.sort_unstable();
                let index = event_by_body
                    .get(&key)
                    .and_then(|indices| indices.first())
                    .copied()
                    .expect("a natural event per local Long body is captured");
                events_mut[index].source_artifact = source;
                events_mut[index].outcome = RootNormalizationOutcome::Simplified(ArtifactId::LOCAL);
            }
            capture
                .graph_mut_for_test()
                .capture_artifact(source, census.planning_context().2, &mut || control.poll())
                .unwrap();
            if let Ok(count) = std::env::var("PLAN_CURVE_CLAUSES") {
                capture
                    .graph_mut_for_test()
                    .pad_clauses_for_test(count.parse().unwrap());
            }
            capture.reseal_counts_for_test();
            measure_one(
                "norm",
                &capture,
                &census,
                &control,
                ClauseDiscovery::Normalization,
                local_longs.len(),
                CurveSampling { units, builds },
            );
        }
        "transient" => {
            let mut script = String::from("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))");
            if std::env::var("PLAN_CURVE_DEEP_SCOPES").as_deref() == Ok("1") {
                for _ in 0..units {
                    script.push_str("(push 1)(assert (not (= (f a) (f b))))");
                }
            } else {
                // Background unit bodies grow independently of the searched transient body.
                for index in 0..units {
                    script.push_str(&format!("(declare-const u{index} Bool)(assert u{index})"));
                }
                script.push_str("(push 1)(assert (not (= (f a) (f b))))");
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_search_owner(&first, &control, &dag, false);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let census = solver.checked_occurrences(&second).unwrap();
            if let Ok(count) = std::env::var("PLAN_CURVE_CLAUSES") {
                capture
                    .graph_mut_for_test()
                    .pad_clauses_for_test(count.parse().unwrap());
            }
            capture.reseal_counts_for_test();
            measure_one(
                "transient",
                &capture,
                &census,
                &control,
                ClauseDiscovery::Transient,
                1,
                CurveSampling { units, builds },
            );
        }
        "local" => {
            let script = plan_index_shape_script("local", units);
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_sat_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let census = solver.checked_occurrences(&second).unwrap();
            let expected = census
                .planning_records()
                .filter(|(_, emission, administrative)| {
                    !administrative && emission.artifact().is_local()
                })
                .count();
            assert!(expected > 0);
            if let Ok(count) = std::env::var("PLAN_CURVE_CLAUSES") {
                capture
                    .graph_mut_for_test()
                    .pad_clauses_for_test(count.parse().unwrap());
            }
            capture.reseal_counts_for_test();
            measure_one(
                "local",
                &capture,
                &census,
                &control,
                ClauseDiscovery::Local,
                expected,
                CurveSampling { units, builds },
            );
        }
        other => panic!("unknown shape {other}"),
    }
}

struct CurveSampling {
    units: usize,
    builds: usize,
}

fn measure_one(
    shape: &str,
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
    target: ClauseDiscovery,
    expected: usize,
    sampling: CurveSampling,
) {
    let CurveSampling { units, builds } = sampling;
    let target_clauses = std::env::var("PLAN_CURVE_CLAUSES")
        .ok()
        .map(|value| value.parse::<usize>().unwrap());
    let graph = capture.graph();
    if let Some(expected) = target_clauses {
        assert_eq!(graph.clauses().len(), expected);
    }
    let records: Vec<_> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .collect();
    let bindings = reference_bindings(graph, control).expect("the reference bindings build");
    let (_, _, _, view) = census.planning_context();
    let (_, snapshot_control, _, _) = census.planning_context();
    let (snapshot, _, _, _) = census.planning_context();
    let inspected: Vec<_> = records
        .iter()
        .map(|(source, emission, _)| (*source, &***emission))
        .collect();
    let distinct_bodies = records
        .iter()
        .map(|(_, emission, _)| {
            let mut body = emission.semantic().to_vec();
            body.sort_unstable();
            body.dedup();
            body
        })
        .collect::<FxHashSet<_>>()
        .len();
    assert!(
        distinct_bodies >= units,
        "the growing-query shape needs distinct bodies"
    );
    super::super::super::replay_plan::build_meter::reset();
    let (actual, cold_ns, lookup_ns) = NeededRecords::tier_cost_for_test(
        graph,
        snapshot,
        snapshot_control,
        &inspected,
        view,
        target,
    )
    .unwrap();
    let physical_counts = super::super::super::replay_plan::build_meter::cold_counts();
    let index_elements = super::super::super::replay_plan::build_meter::elements() / 5;
    let index_builds = super::super::super::replay_plan::build_meter::builds() / 5;
    let view_elements = super::super::super::replay_plan::build_meter::view_elements() / 5;
    let mut tier_counts = std::collections::BTreeMap::new();
    let mut unresolved = 0;
    for result in &actual {
        match result {
            Ok(Some((_, discovery, _))) => {
                *tier_counts.entry(*discovery as usize).or_insert(0) += 1
            }
            _ => unresolved += 1,
        }
    }
    let probe_indices: Vec<_> = actual
        .iter()
        .enumerate()
        .filter_map(|(index, result)| {
            matches!(result, Ok(Some((_, discovery, _))) if *discovery == target).then_some(index)
        })
        .collect();
    let probe_count = graph.clauses().len();
    let probes: Vec<_> = (0..probe_count)
        .map(|index| inspected[probe_indices[index % probe_indices.len()]])
        .collect();
    let (probe_results, probe_cold_ns, probe_lookup_ns) =
        NeededRecords::tier_cost_for_test(graph, snapshot, snapshot_control, &probes, view, target)
            .unwrap();
    let probe_counts = super::super::super::replay_plan::build_meter::cold_counts();
    assert!(probe_results
        .iter()
        .all(|result| matches!(result, Ok(Some((_, discovery, _))) if *discovery == target)));
    const FIXED_QUERY_KEYS: usize = 32;
    let fixed_keys = probe_indices.len().min(FIXED_QUERY_KEYS);
    let fixed_probes: Vec<_> = (0..probe_count)
        .map(|index| inspected[probe_indices[index % fixed_keys]])
        .collect();
    let (fixed_results, fixed_cold_ns, fixed_lookup_ns) = NeededRecords::tier_cost_for_test(
        graph,
        snapshot,
        snapshot_control,
        &fixed_probes,
        view,
        target,
    )
    .unwrap();
    let fixed_counts = super::super::super::replay_plan::build_meter::cold_counts();
    eprintln!("PLAN-INPUTS shape={shape} clauses={} events={} links={} physical_occurrences={} distinct_bodies={distinct_bodies} probes={probe_count} fixed_keys={fixed_keys} cold_samples=5 cold_ns={cold_ns} probe_cold_ns={probe_cold_ns} fixed_cold_ns={fixed_cold_ns} physical_counts={physical_counts:?} probe_counts={probe_counts:?} fixed_counts={fixed_counts:?}", graph.clauses().len(), graph.normalizations().len(), graph.links().len(), records.len());
    assert!(fixed_results
        .iter()
        .all(|result| matches!(result, Ok(Some((_, discovery, _))) if *discovery == target)));
    drop(fixed_results);
    let before_ns = if std::env::var("PLAN_CURVE_REFERENCE").as_deref() == Ok("1") {
        let start = std::time::Instant::now();
        for (index, (source, _)) in probes.iter().enumerate() {
            let emission = records[probe_indices[index % probe_indices.len()]].1;
            let reference = reference_resolve(
                graph,
                control,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            );
            assert_eq!(probe_results[index], reference);
        }
        Some(start.elapsed().as_nanos())
    } else {
        None
    };
    let target_count = tier_counts.get(&(target as usize)).copied().unwrap_or(0);
    assert_eq!(
        target_count,
        expected,
        "{shape}: the target tier resolved {target_count}, expected {expected} (tiers: {tier_counts:?})"
    );
    assert_eq!(
        unresolved, 0,
        "{shape}: {unresolved} occurrences do not resolve under the frozen reference"
    );
    let definition_before = super::super::super::replay_plan::build_meter::definition_visits();
    let mut samples = Vec::new();
    let mut lineage_hops = 0;
    for _ in 0..builds {
        let start = std::time::Instant::now();
        let plan = ReplayPlan::build(capture, census).expect("the plan builds");
        samples.push(start.elapsed().as_nanos());
        lineage_hops = plan
            .records
            .iter()
            .filter_map(|record| graph.metadata().get(record))
            .map(|metadata| match metadata.validity() {
                crate::engine::artifact::ValidityContext::Scoped(scope) => snapshot
                    .scope()
                    .depth
                    .saturating_sub(scope.identity().depth),
                _ => 0,
            })
            .sum::<usize>();
    }
    samples.sort_unstable();
    let after_ns = samples[samples.len() / 2];
    eprintln!("PLAN-WHOLE shape={shape} units={units} occurrences={} clauses={} events={} links={} median_ns={after_ns} builds={builds} samples_ns={samples:?}", records.len(), graph.clauses().len(), graph.normalizations().len(), graph.links().len());
    let definition_visits = (super::super::super::replay_plan::build_meter::definition_visits()
        - definition_before)
        / builds;
    let occurrences = records.len();
    eprintln!(
        "PLAN-CURVE shape={shape} units={units} clauses={} occurrences={occurrences} target_count={target_count} tier_counts={tier_counts:?} cold_us_per_occ={:.3} lookup_us_per_target={:.3} plan_us_per_occ={:.3} before_ns={before_ns:?} probes={probe_count} index_elements={index_elements} index_builds={index_builds} view_elements={view_elements} definition_visits={definition_visits} lineage_hops={lineage_hops} probe_cold_us_per_occ={:.3} probe_lookup_us_per_occ={:.3} fixed_keys={fixed_keys} fixed_cold_us_per_occ={:.3} fixed_lookup_us_per_occ={:.3} builds={builds} activation={}",
        graph.clauses().len(),
        cold_ns as f64 / occurrences as f64 / 1000.0,
        lookup_ns as f64 / 1000.0,
        after_ns as f64 / occurrences as f64 / 1000.0,
        probe_cold_ns as f64 / probe_count as f64 / 1000.0,
        probe_lookup_ns as f64 / 1000.0,
        fixed_cold_ns as f64 / probe_count as f64 / 1000.0,
        fixed_lookup_ns as f64 / 1000.0,
        view.activation().len(),
    );
}

#[test]
fn replay_plan_single_body_exact_index_checks_the_projected_key() {
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert q)(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (source, target, position) = census
        .planning_records()
        .find_map(|(source, emission, administrative)| {
            if administrative
                || !matches!(source, CheckedOccurrenceSource::Binary { .. })
                || emission.artifact().is_local()
            {
                return None;
            }
            let mut rows = capture
                .graph()
                .clauses()
                .iter()
                .enumerate()
                .filter(|(_, clause)| clause.artifact == emission.artifact());
            let (position, clause) = rows.next()?;
            if rows.next().is_some()
                || !matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::Root { .. }
                )
            {
                return None;
            }
            Some((source, emission, position))
        })
        .expect("a binary occurrence has one captured root body");
    let (_, _, _, view) = census.planning_context();
    let marker = Var(1000).pos();
    assert!(!view.is_selector(marker.var()));
    assert!(!target.semantic().contains(&marker));
    let (record, ordinal) = {
        let clause = &capture.graph().clauses()[position];
        (clause.record, clause.ordinal)
    };
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        record,
        ordinal,
    ) = vec![marker].into_boxed_slice();
    plan_index_settle(&mut capture, &census);
    let bindings = reference_bindings(capture.graph(), &control).unwrap();
    let expected = reference_resolve(
        capture.graph(),
        &control,
        &bindings,
        source,
        target,
        view,
        &mut ReferenceCounters::default(),
    );
    assert_eq!(
        expected,
        Ok(None),
        "the sole stored body does not project to the occurrence"
    );
    assert_eq!(
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, target, view),
        expected
    );
    let (duplicate_position, duplicate_record, duplicate_ordinal) = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .find(|(_, clause)| {
            clause.record != record
                && matches!(
                    capture.graph().introductions()[clause.record],
                    IntroductionRecipe::Root { .. }
                )
        })
        .map(|(position, clause)| (position, clause.record, clause.ordinal))
        .expect("a second root supplies a distinct origin");
    for (record, ordinal) in [(record, ordinal), (duplicate_record, duplicate_ordinal)] {
        *plan_index_local_clause_mut(
            capture.graph_mut_for_test().introductions_mut_for_test(),
            record,
            ordinal,
        ) = target.semantic().into();
    }
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(duplicate_position, target.artifact());
    assert_eq!(
        capture
            .graph()
            .clauses()
            .iter()
            .filter(|clause| clause.artifact == target.artifact())
            .count(),
        2,
        "the exact index has one projected body and two distinct origins"
    );
    plan_index_settle(&mut capture, &census);
    let expected = Err(reference_rejected(ReplayIncompatibility::InvalidRecipe));
    assert_eq!(
        reference_resolve(
            capture.graph(),
            &control,
            &reference_bindings(capture.graph(), &control).unwrap(),
            source,
            target,
            view,
            &mut ReferenceCounters::default(),
        ),
        expected
    );
    assert_eq!(
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, target, view),
        expected
    );
}

fn plan_index_shape_script(shape: &str, units: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)");
    if shape == "local" {
        script.push_str("(declare-sort U 0)(declare-const p Bool)");
    }
    for index in 0..units {
        match shape {
            "local" => script.push_str(&format!(
                "(declare-const a{index} U)(declare-const b{index} U)(declare-const q{index} Bool)"
            )),
            "xor" => script.push_str(&format!(
                "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)"
            )),
            _ => panic!("unknown shape {shape}"),
        }
    }
    match shape {
        "local" => {
            for index in 0..units {
                script.push_str(&format!(
                    "(assert (or (and (= a{index} b{index}) p) (and (= a{index} b{index}) q{index})))"
                ));
            }
            script.push_str("(check-sat-assuming (p))");
        }
        "xor" => {
            for index in 0..units {
                script.push_str(&format!("(assert (xor (not p{index}) q{index} r{index}))"));
            }
            script.push_str("(check-sat)");
        }
        _ => panic!("unknown shape {shape}"),
    }
    script
}

#[test]
fn replay_plan_index_work_is_linear_across_sizes() {
    // Each unit-assertion shape is built at two sizes; every artifact
    // carries a bounded number of clauses, so the plan build's ticks
    // per occurrence must stay within a constant band instead of
    // growing with the capture.
    for (shape, small, large) in [("local", 200usize, 400usize), ("xor", 200usize, 400usize)] {
        let (small_ticks, small_occ) = plan_index_shape_build_ticks(shape, small);
        let (large_ticks, large_occ) = plan_index_shape_build_ticks(shape, large);
        assert!(
            large_ticks as f64 / large_occ as f64
                <= 1.5 * (small_ticks as f64 / small_occ as f64) + 2.0,
            "{shape}: ticks per occurrence grow with the capture: {small_ticks}/{small_occ} -> {large_ticks}/{large_occ}"
        );
    }
}

fn plan_index_shape_build_ticks(shape: &str, units: usize) -> (usize, usize) {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let script = plan_index_shape_script(shape, units);
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(300_000)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        Duration::ZERO
    });
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let occurrences = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .count();
    let base = ticks.get();
    ReplayPlan::build(&capture, &census).expect("the plan builds");
    (ticks.get() - base, occurrences)
}

const PLAN_INDEX_SCOPED: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))";

fn plan_index_local_clause(intros: &[IntroductionRecipe], record: usize, ordinal: u32) -> &[Lit] {
    match &intros[record] {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => &clauses[ordinal as usize],
        other => panic!("local default gate expected: {other:?}"),
    }
}

fn plan_index_local_clause_mut(
    intros: &mut [IntroductionRecipe],
    record: usize,
    ordinal: u32,
) -> &mut Box<[Lit]> {
    match &mut intros[record] {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. } => &mut clauses[ordinal as usize],
        other => panic!("local default gate expected: {other:?}"),
    }
}

fn plan_index_copy_clause_body(capture: &mut CaptureCarrier, from: (usize, u32), to: (usize, u32)) {
    let body: Box<[Lit]> = plan_index_local_clause(capture.graph().introductions(), from.0, from.1)
        .to_vec()
        .into_boxed_slice();
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        to.0,
        to.1,
    ) = body;
}

fn plan_index_push_clause_literal(
    capture: &mut CaptureCarrier,
    record: usize,
    ordinal: u32,
    lit: Lit,
) {
    let clause = plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        record,
        ordinal,
    );
    let mut updated: Vec<Lit> = clause.to_vec();
    updated.push(lit);
    *clause = updated.into_boxed_slice();
}

fn plan_index_dup_first_clause_literal(capture: &mut CaptureCarrier, record: usize, ordinal: u32) {
    let clause = plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        record,
        ordinal,
    );
    let first = clause[0];
    let mut updated: Vec<Lit> = clause.to_vec();
    updated.push(first);
    *clause = updated.into_boxed_slice();
}

fn plan_index_local_roles(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> (Vec<(usize, usize, u32)>, usize, usize) {
    let (_, _, _, view) = census.planning_context();
    let graph = capture.graph();
    let local_ctx = graph.local_context().expect("a local context is recorded");
    let local: Vec<(usize, usize, u32)> = graph
        .clauses()
        .iter()
        .enumerate()
        .filter(|(_, clause)| clause.artifact == local_ctx)
        .map(|(index, clause)| (index, clause.record, clause.ordinal))
        .collect();
    assert!(
        local.len() >= 4,
        "the local layout needs at least four clauses: {local:?}"
    );
    let target = census
        .planning_records()
        .find(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .map(|(_, emission, _)| emission)
        .expect("a local emission is present");
    let target_sem: FxHashSet<Lit> = target.semantic().iter().copied().collect();
    let bindings = reference_bindings(graph, control).expect("the reference bindings build");
    let mut stats = ReferenceCounters::default();
    let match_index = local
        .iter()
        .position(|&(_, record, ordinal)| {
            reference_body(
                graph,
                &bindings,
                &mut stats,
                ClauseOrigin { record, ordinal },
            )
            .ok()
            .is_some_and(|body| {
                body.iter()
                    .copied()
                    .filter(|&literal| !view.is_selector(literal.var()))
                    .collect::<FxHashSet<_>>()
                    == target_sem
            })
        })
        .expect("a local clause matches the target emission");
    let sibling_index = (match_index + 1) % local.len();
    assert_ne!(
        local[match_index], local[sibling_index],
        "two distinct local origins are required"
    );
    (local, match_index, sibling_index)
}

fn plan_index_settle(
    capture: &mut CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
) {
    capture.reseal_counts_for_test();
    let (_, _, _, view) = census.planning_context();
    capture.validate(view.transaction()).unwrap();
}

fn plan_index_check_fixture(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
    expected: Option<RetainedPreparationError>,
) {
    let (_, refusal) = reference_plan_entries(capture, census, control);
    assert_eq!(refusal, expected, "the fixture must settle as expected");
    assert_plan_matches_reference(capture, census, control);
}

#[test]
fn replay_plan_local_index_fixtures_match_the_frozen_reference() {
    let missing = Some(reference_rejected(ReplayIncompatibility::MissingRecipe));
    let ambiguous = Some(reference_rejected(ReplayIncompatibility::InvalidRecipe));

    // A positive selector in an unmatched local candidate still refuses the plan.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (_, _, _, view) = census.planning_context();
        let (local, match_index, _) = plan_index_local_roles(&capture, &census, &control);
        let selector = view
            .selector_variables()
            .next()
            .expect("a selector variable");
        let (refuse_index, refuse_record, refuse_ordinal) = local[local.len() - 1];
        assert_ne!(
            refuse_index, local[match_index].0,
            "the refusing candidate must be unmatched"
        );
        plan_index_push_clause_literal(&mut capture, refuse_record, refuse_ordinal, selector.pos());
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, missing);
    }

    // The refusing body comes first in capture order, so it wins over the ambiguity.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (_, _, _, view) = census.planning_context();
        let (local, match_index, sibling_index) =
            plan_index_local_roles(&capture, &census, &control);
        let selector = view
            .selector_variables()
            .next()
            .expect("a selector variable");
        assert_ne!(
            local[0].0, local[match_index].0,
            "the first clause must not be the match"
        );
        plan_index_copy_clause_body(
            &mut capture,
            (local[match_index].1, local[match_index].2),
            (local[sibling_index].1, local[sibling_index].2),
        );
        plan_index_push_clause_literal(&mut capture, local[0].1, local[0].2, selector.pos());
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, missing);
    }

    // The second distinct origin comes first in capture order, so the ambiguity wins.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (_, _, _, view) = census.planning_context();
        let (local, _, _) = plan_index_local_roles(&capture, &census, &control);
        let selector = view
            .selector_variables()
            .next()
            .expect("a selector variable");
        assert_ne!(
            local[0].0, local[1].0,
            "two distinct local clauses are required"
        );
        plan_index_copy_clause_body(
            &mut capture,
            (local[0].1, local[0].2),
            (local[1].1, local[1].2),
        );
        plan_index_push_clause_literal(
            &mut capture,
            local[local.len() - 1].1,
            local[local.len() - 1].2,
            selector.pos(),
        );
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, ambiguous);
    }

    // A duplicated literal in the candidate body projects to the same set.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (local, match_index, _) = plan_index_local_roles(&capture, &census, &control);
        plan_index_dup_first_clause_literal(
            &mut capture,
            local[match_index].1,
            local[match_index].2,
        );
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, None);
    }

    // A negated selector merges one candidate into another's projected body.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (_, _, _, view) = census.planning_context();
        let (local, match_index, sibling_index) =
            plan_index_local_roles(&capture, &census, &control);
        let selector = view
            .selector_variables()
            .next()
            .expect("a selector variable");
        plan_index_copy_clause_body(
            &mut capture,
            (local[match_index].1, local[match_index].2),
            (local[sibling_index].1, local[sibling_index].2),
        );
        plan_index_push_clause_literal(
            &mut capture,
            local[sibling_index].1,
            local[sibling_index].2,
            selector.neg(),
        );
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, ambiguous);
    }

    // Two distinct origins with equal bodies are ambiguous.
    {
        let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p))");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        let (local, match_index, _) = plan_index_local_roles(&capture, &census, &control);
        let other = local.len() - 1;
        assert_ne!(other, match_index, "a distinct clause is required");
        plan_index_copy_clause_body(
            &mut capture,
            (local[match_index].1, local[match_index].2),
            (local[other].1, local[other].2),
        );
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(&capture, &census, &control, ambiguous);
    }
}

// ---------------------------------------------------------------------------
// fixtures: body refusals, refusal-versus-ambiguity precedence, the
// re-ask of a refused build, root-consequence capture order, local event
// selection, and a stop latched inside the lazy local index build.
// ---------------------------------------------------------------------------

/// A stored clause body naming a term reference no introduction binds:
/// resolving its origin refuses with MissingRecipe.
fn plan_order_missing_term_body() -> Box<[super::super::super::structural_capture::CapturedLiteral]>
{
    use super::super::super::structural_capture::CapturedLiteral;
    vec![CapturedLiteral {
        atom: CapturedAtom::Term(CapturedTerm::Derived(usize::MAX)),
        positive: true,
    }]
    .into_boxed_slice()
}

/// Retargets the clause row at `position` to a new trailing record whose
/// stored body names the non-existent term, leaving the row's artifact
/// untouched.
fn plan_order_damage_clause_body(capture: &mut CaptureCarrier, position: usize) {
    let record = capture.graph().introductions().len();
    capture.graph_mut_for_test().insert_introduction_for_test(
        record,
        IntroductionRecipe::TrustedLearned {
            clause: plan_order_missing_term_body(),
            scope: None,
        },
    );
    capture
        .graph_mut_for_test()
        .set_clause_record_to(position, record);
    capture
        .graph_mut_for_test()
        .set_clause_ordinal_to(position, 0);
}

fn plan_order_xor_local_roles(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> (usize, Vec<(usize, usize, u32)>, usize) {
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let (_, _, _, view) = census.planning_context();
    let graph = capture.graph();
    let local_ctx = graph.local_context().expect("a local context is recorded");
    let local: Vec<(usize, usize, u32)> = graph
        .clauses()
        .iter()
        .enumerate()
        .filter(|(_, clause)| {
            clause.artifact.is_local() || Some(clause.artifact) == Some(local_ctx)
        })
        .map(|(index, clause)| (index, clause.record, clause.ordinal))
        .collect();
    assert!(
        local.len() >= 9,
        "the XOR capture carries nine local clauses: {local:?}"
    );
    let ordinal = census
        .planning_records()
        .position(|(source, emission, administrative)| {
            !administrative
                && emission.artifact().is_local()
                && matches!(source, CheckedOccurrenceSource::Long { .. })
        })
        .expect("a local long occurrence is planned");
    let (_, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let target_sem: FxHashSet<Lit> = emission.semantic().iter().copied().collect();
    let bindings = reference_bindings(graph, control).expect("the reference bindings build");
    let mut stats = ReferenceCounters::default();
    let match_index = local
        .iter()
        .position(|&(_, record, clause_ordinal)| {
            reference_body(
                graph,
                &bindings,
                &mut stats,
                ClauseOrigin {
                    record,
                    ordinal: clause_ordinal,
                },
            )
            .ok()
            .is_some_and(|body| {
                body.iter()
                    .copied()
                    .filter(|&literal| !view.is_selector(literal.var()))
                    .collect::<FxHashSet<_>>()
                    == target_sem
            })
        })
        .expect("a local clause matches the local emission");
    (ordinal, local, match_index)
}

fn plan_order_missing_refusal() -> RetainedPreparationError {
    reference_rejected(ReplayIncompatibility::MissingRecipe)
}

fn plan_order_ambiguous_refusal() -> RetainedPreparationError {
    reference_rejected(ReplayIncompatibility::InvalidRecipe)
}

/// F1. A captured clause whose body cannot be resolved (its record names a
/// term reference that does not exist), placed in capture order before two
/// clauses that are an ambiguity for the same local occurrence: the plan
/// reports the body refusal, not the ambiguity. The second case puts the
/// ambiguity row immediately after the refusing row.
#[test]
fn replay_plan_local_body_refusal_precedes_an_ambiguity() {
    use super::super::super::replay_plan::NeededRecords;
    for (name, adjacent) in [("wide", false), ("adjacent", true)] {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let (ordinal, local, match_index) = plan_order_xor_local_roles(&capture, &census, &control);
        let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
        let ambiguity_index = match_index + if adjacent { 3 } else { 4 };
        let refuse_index = if adjacent { match_index + 2 } else { 0 };
        assert!(
            local[refuse_index].0 < local[ambiguity_index].0,
            "{name}: the refusing row precedes the ambiguity row"
        );
        // The ambiguity: a distinct origin carrying the match's body.
        plan_index_copy_clause_body(
            &mut capture,
            (local[match_index].1, local[match_index].2),
            (local[ambiguity_index].1, local[ambiguity_index].2),
        );
        // The refusal: the row's record is retargeted to a record whose
        // stored body names a term reference no introduction binds.
        plan_order_damage_clause_body(&mut capture, local[refuse_index].0);
        plan_index_settle(&mut capture, &census);
        // The Unit occurrence's exact tier scans every art-0 row, so the
        // damaged row refuses the whole plan with the body refusal, in both
        // orderings.
        let expected = Some(plan_order_missing_refusal());
        plan_index_check_fixture(&capture, &census, &control, expected);
        // At the local occurrence itself the plan reports the body refusal,
        // not the ambiguity, exactly as the frozen reference does.
        let (_, _, _, view) = census.planning_context();
        let actual = NeededRecords::resolve_for_test(
            capture.graph(),
            &second,
            &control,
            source,
            emission,
            view,
        );
        let reference = reference_resolve(
            capture.graph(),
            &control,
            &reference_bindings(capture.graph(), &control).unwrap(),
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(
            actual, reference,
            "{name}: the local tier diverges from the frozen reference"
        );
        assert!(
            matches!(
                actual,
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
                ))
            ),
            "{name}: the body refusal must be reported, not the ambiguity: {actual:?}"
        );
        assert!(census.certificate().failure.is_none());
        assert!(census.certificate().ready_for_search());
    }
}

/// F2. The same three clauses with the ambiguity first in capture order:
/// the plan reports the ambiguity, not the later body refusal.
#[test]
fn replay_plan_local_ambiguity_precedes_a_body_refusal() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let (ordinal, local, match_index) = plan_order_xor_local_roles(&capture, &census, &control);
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let ambiguity_index = match_index + 4;
    let refuse_index = match_index + 5;
    assert!(
        local[ambiguity_index].0 < local[refuse_index].0,
        "the ambiguity row precedes the refusing row"
    );
    plan_index_copy_clause_body(
        &mut capture,
        (local[match_index].1, local[match_index].2),
        (local[ambiguity_index].1, local[ambiguity_index].2),
    );
    plan_order_damage_clause_body(&mut capture, local[refuse_index].0);
    plan_index_settle(&mut capture, &census);
    // The Unit occurrence's exact tier scans every art-0 row, so the
    // damaged row refuses the whole plan before the ambiguity is reached;
    // the ambiguity itself is asserted at the local occurrence below.
    plan_index_check_fixture(
        &capture,
        &census,
        &control,
        Some(plan_order_missing_refusal()),
    );
    let (_, _, _, view) = census.planning_context();
    let actual =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view);
    let reference = reference_resolve(
        capture.graph(),
        &control,
        &reference_bindings(capture.graph(), &control).unwrap(),
        source,
        emission,
        view,
        &mut ReferenceCounters::default(),
    );
    assert_eq!(
        actual, reference,
        "the local tier diverges from the frozen reference"
    );
    assert!(
        matches!(
            actual,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
            ))
        ),
        "the earlier ambiguity must be reported: {actual:?}"
    );
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// F3. After the F1 refusal, the same plan asked again reports the same
/// refusal: a failed build is never cached as an empty index, so the second
/// ask cannot fall through to a later tier.
#[test]
fn replay_plan_a_refused_local_build_is_never_cached_as_an_empty_index() {
    use super::super::super::replay_plan::NeededRecords;
    use crate::engine::sat::retained::{CheckedOccurrenceSource, InspectedRawEmission};
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let (ordinal, local, match_index) = plan_order_xor_local_roles(&capture, &census, &control);
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    plan_index_copy_clause_body(
        &mut capture,
        (local[match_index].1, local[match_index].2),
        (local[match_index + 4].1, local[match_index + 4].2),
    );
    plan_order_damage_clause_body(&mut capture, local[0].0);
    plan_index_settle(&mut capture, &census);
    plan_index_check_fixture(
        &capture,
        &census,
        &control,
        Some(plan_order_missing_refusal()),
    );
    let (_, _, _, view) = census.planning_context();
    let occurrences: Vec<(CheckedOccurrenceSource, &InspectedRawEmission)> =
        vec![(source, emission), (source, emission)];
    let results = NeededRecords::resolve_sequence_for_test(
        capture.graph(),
        &second,
        &control,
        &occurrences,
        view,
    )
    .expect("the replay index builds");
    assert_eq!(results.len(), 2, "the same occurrence is asked twice");
    for (ask, result) in results.iter().enumerate() {
        assert_eq!(
            *result,
            Err(plan_order_missing_refusal()),
            "ask {ask}: the same body refusal must be reported: {result:?}"
        );
    }
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// M11 fixture. A local body refusal is reported from the local index even
/// when the event tier cannot re-derive it: the target occurrence's only
/// matching local-source event is deafened, so no other tier walks the
/// refusing row. Swallowing the build error into an empty index would drop
/// the refusal entirely.
#[test]
fn replay_plan_local_build_refusal_survives_a_deaf_event_tier() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    let local_ctx = graph.local_context().expect("a local context is recorded");
    let (target_source, target, _) = census
        .planning_records()
        .find(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .expect("a local emission is present");
    let raw: FxHashSet<Lit> = target.raw().iter().copied().collect();
    let matching: Vec<usize> = (0..graph.normalizations().len())
        .filter(|&index| {
            let event = &graph.normalizations()[index];
            (event.source_artifact.is_local() || event.source_artifact == local_ctx)
                && event.output.iter().copied().collect::<FxHashSet<_>>() == raw
        })
        .collect();
    assert_eq!(
        matching.len(),
        1,
        "exactly one local-source event matches the target's raw body: {matching:?}"
    );
    assert!(
        !matches!(
            target_source,
            CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
        ),
        "the root-consequence tier must not be able to re-derive the refusal"
    );
    // Deafen the match so the event tier's row walk never runs for this
    // occurrence.
    capture.graph_mut_for_test().normalizations_mut_for_test()[matching[0]].output =
        vec![Var(9999).pos()].into_boxed_slice();
    // Refuse the first local row's body.
    let (local_rows, _, _) = plan_index_local_roles(&capture, &census, &control);
    plan_order_damage_clause_body(&mut capture, local_rows[0].0);
    plan_index_settle(&mut capture, &census);
    let (_, _, _, view) = census.planning_context();
    let actual = NeededRecords::resolve_for_test(
        capture.graph(),
        &second,
        &control,
        target_source,
        target,
        view,
    );
    let reference = reference_resolve(
        capture.graph(),
        &control,
        &reference_bindings(capture.graph(), &control).unwrap(),
        target_source,
        target,
        view,
        &mut ReferenceCounters::default(),
    );
    assert_eq!(
        actual, reference,
        "the local tier diverges from the frozen reference"
    );
    assert!(
        matches!(
            actual,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
            ))
        ),
        "the build refusal must be reported: {actual:?}"
    );
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// F4. Two local clauses with equal projected bodies and different origins
/// are a read-only refusal, whatever their capture order.
#[test]
fn replay_plan_local_equal_bodies_refuse_in_every_capture_order() {
    use super::super::super::replay_plan::NeededRecords;
    for (name, sibling_first) in [("match first", false), ("sibling first", true)] {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let (ordinal, local, match_index) = plan_order_xor_local_roles(&capture, &census, &control);
        let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
        let second_index = if sibling_first { 0 } else { match_index + 4 };
        assert_ne!(
            local[second_index].1, local[match_index].1,
            "{name}: a distinct origin is required"
        );
        plan_index_copy_clause_body(
            &mut capture,
            (local[match_index].1, local[match_index].2),
            (local[second_index].1, local[second_index].2),
        );
        plan_index_settle(&mut capture, &census);
        let expected = if sibling_first {
            Some(plan_order_missing_refusal())
        } else {
            Some(plan_order_ambiguous_refusal())
        };
        plan_index_check_fixture(&capture, &census, &control, expected);
        let (_, _, _, view) = census.planning_context();
        let actual = NeededRecords::resolve_for_test(
            capture.graph(),
            &second,
            &control,
            source,
            emission,
            view,
        );
        assert!(
            matches!(
                actual,
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
                ))
            ),
            "{name}: two distinct local origins with equal bodies must refuse: {actual:?}"
        );
        assert!(census.certificate().failure.is_none());
        assert!(census.certificate().ready_for_search());
    }
}

type PlanOrderPair = (
    Result<
        Option<(
            super::super::super::replay_plan::ClauseOrigin,
            super::super::super::replay_plan::ClauseDiscovery,
            Vec<ArtifactId>,
        )>,
        RetainedPreparationError,
    >,
    ReferenceResult<Option<ReferenceClause>>,
);

/// Resolves the Unit occurrence of the capture through the plan and the
/// frozen reference.
fn plan_order_resolve_root_pair(
    capture: &CaptureCarrier,
    second: &QuerySnapshot,
    control: &CheckControl,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
) -> PlanOrderPair {
    use super::super::super::replay_plan::NeededRecords;
    let (source, emission, _) = census.planning_records().next().unwrap();
    assert!(matches!(
        source,
        crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
    ));
    let (_, _, _, view) = census.planning_context();
    let actual =
        NeededRecords::resolve_for_test(capture.graph(), second, control, source, emission, view);
    let reference = reference_resolve(
        capture.graph(),
        control,
        &reference_bindings(capture.graph(), control).unwrap(),
        source,
        emission,
        view,
        &mut ReferenceCounters::default(),
    );
    (actual, reference)
}

/// Silences the normalization events, moves every Unit-artifact row that
/// carries (or cannot resolve to) the Unit sem onto a foreign non-lineage
/// artifact, and identifies the Unit row plus three further safe rows of
/// the Unit's artifact.
fn plan_order_root_rows(
    capture: &mut CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> (usize, usize, usize, usize) {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    for event in capture.graph_mut_for_test().normalizations_mut_for_test() {
        event.outcome = RootNormalizationOutcome::Tautology;
    }
    let (_, emission, _) = census
        .planning_records()
        .next()
        .expect("the first planning record is present");
    let unit_artifact = emission.artifact();
    let (_, _, _, view) = census.planning_context();
    let sem_set: FxHashSet<Lit> = emission
        .semantic()
        .iter()
        .copied()
        .filter(|literal| !view.is_selector(literal.var()))
        .collect();
    let bindings =
        reference_bindings(capture.graph(), control).expect("the reference bindings build");
    let rows: Vec<(usize, usize, u32, ArtifactId)> = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .map(|(index, clause)| (index, clause.record, clause.ordinal, clause.artifact))
        .collect();
    let foreign_artifact = rows
        .iter()
        .find(|row| {
            !row.3.is_local() && row.3 != unit_artifact && !emission.ancestry_contains(row.3)
        })
        .map(|row| row.3)
        .expect("a foreign non-lineage artifact exists");
    let mut unit_row = None;
    let mut safe: Vec<usize> = Vec::new();
    for (index, record, ordinal, artifact) in rows {
        if artifact != unit_artifact {
            continue;
        }
        let body = reference_body(
            capture.graph(),
            &bindings,
            &mut ReferenceCounters::default(),
            ClauseOrigin { record, ordinal },
        );
        let matched = body.as_ref().ok().is_some_and(|body| {
            body.iter()
                .copied()
                .filter(|literal| !view.is_selector(literal.var()))
                .collect::<FxHashSet<_>>()
                == sem_set
        });
        if matched {
            unit_row.get_or_insert(index);
        }
        if matched || body.is_err() {
            capture
                .graph_mut_for_test()
                .set_clause_artifact_to(index, foreign_artifact);
        } else {
            safe.push(index);
        }
    }
    let unit_row = unit_row.expect("the Unit's own row is captured");
    assert!(
        safe.len() >= 3,
        "three Unit-artifact rows with other resolvable bodies are required: {safe:?}"
    );
    (unit_row, safe[0], safe[1], safe[2])
}

/// F5. Two root-consequence candidates taken in reverse capture order:
/// the plan reports the same origin as the frozen reference. The first
/// case keeps the candidates' origins equal; the second gives them
/// distinct origins plus a refusing row whose capture position, not its
/// record, decides the outcome.
#[test]
fn replay_plan_root_candidates_in_reverse_capture_order_match_the_reference() {
    use super::super::super::replay_plan::ClauseDiscovery;
    // Equal origins, both orders: the same origin must be discovered.
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (_unit_row, cand_a, cand_b, _) = plan_order_root_rows(&mut capture, &census, &control);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_a, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_b, ArtifactId::LOCAL);
    let (record_a, ordinal_a) = {
        let clause = &capture.graph().clauses()[cand_a];
        (clause.record, clause.ordinal)
    };
    capture
        .graph_mut_for_test()
        .set_clause_record_to(cand_b, record_a);
    capture
        .graph_mut_for_test()
        .set_clause_ordinal_to(cand_b, ordinal_a);
    {
        let semantic: Vec<Lit> = emission.semantic().to_vec();
        *plan_index_local_clause_mut(
            capture.graph_mut_for_test().introductions_mut_for_test(),
            record_a,
            ordinal_a,
        ) = semantic.into_boxed_slice();
    }
    for (name, reversed) in [("capture order", false), ("reversed", true)] {
        if reversed {
            capture
                .graph_mut_for_test()
                .clauses_mut_for_test()
                .swap(cand_a, cand_b);
        }
        plan_index_settle(&mut capture, &census);
        let (actual, reference) =
            plan_order_resolve_root_pair(&capture, &second, &control, &census);
        assert_eq!(
            actual, reference,
            "{name}: the root tier diverges from the frozen reference"
        );
        match &actual {
            Ok(Some((origin, discovery, _))) => {
                assert_eq!(
                    (origin.record, origin.ordinal),
                    (record_a, ordinal_a),
                    "{name}: the same origin must be discovered"
                );
                assert!(
                    matches!(discovery, ClauseDiscovery::RootConsequence),
                    "{name}: the discovery must be a root consequence"
                );
            }
            other => panic!("{name}: the Unit occurrence must resolve: {other:?}"),
        }
    }

    // Distinct origins plus a refusing row: the refusing row captures
    // before the candidates and carries the record introduced by the
    // damage, beyond the candidates'. Capture order reports the body
    // refusal; iterating the candidates in record order instead would
    // report the distinct-origin ambiguity, so the capture order is what
    // decides.
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (_unit_row, cand_a, cand_b, break_row) =
        plan_order_root_rows(&mut capture, &census, &control);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_a, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_b, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(break_row, ArtifactId::LOCAL);
    let (record_a, ordinal_a) = {
        let clause = &capture.graph().clauses()[cand_a];
        (clause.record, clause.ordinal)
    };
    let (record_b, ordinal_b) = {
        let clause = &capture.graph().clauses()[cand_b];
        (clause.record, clause.ordinal)
    };
    assert_ne!(
        (record_a, ordinal_a),
        (record_b, ordinal_b),
        "the candidates must carry distinct origins"
    );
    let semantic: Vec<Lit> = emission.semantic().to_vec();
    let intros = capture.graph_mut_for_test().introductions_mut_for_test();
    *plan_index_local_clause_mut(intros, record_a, ordinal_a) = semantic.clone().into_boxed_slice();
    *plan_index_local_clause_mut(intros, record_b, ordinal_b) = semantic.into_boxed_slice();
    plan_order_damage_clause_body(&mut capture, break_row);
    let break_record = capture.graph().clauses()[break_row].record;
    assert!(
        break_record > record_a && break_record > record_b,
        "the refusing row must carry a record beyond the candidates'"
    );
    // The refusing row captures before the candidates.
    capture
        .graph_mut_for_test()
        .clauses_mut_for_test()
        .swap(cand_a, break_row);
    plan_index_settle(&mut capture, &census);
    let (actual, reference) = plan_order_resolve_root_pair(&capture, &second, &control, &census);
    assert_eq!(
        actual, reference,
        "the root tier diverges from the frozen reference"
    );
    assert!(
        matches!(
            actual,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
            ))
        ),
        "the earlier refusing row must be reported: {actual:?}"
    );
}

/// F8. Root tier: two ancestry rows carry the Unit's body and a refusing
/// ancestry row captures after them; the distinct-origin ambiguity is
/// reported, not the later refusal.
#[test]
fn replay_plan_root_ambiguity_before_refusal_is_reported() {
    use super::super::super::replay_plan::ClauseDiscovery;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (_unit_row, cand_a, cand_b, break_row) =
        plan_order_root_rows(&mut capture, &census, &control);
    let (cand_a_record, cand_a_ordinal) = (
        capture.graph().clauses()[cand_a].record,
        capture.graph().clauses()[cand_a].ordinal,
    );
    let (cand_b_record, cand_b_ordinal) = (
        capture.graph().clauses()[cand_b].record,
        capture.graph().clauses()[cand_b].ordinal,
    );
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_a, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_b, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(break_row, ArtifactId::LOCAL);
    let semantic: Vec<Lit> = emission.semantic().to_vec();
    {
        let intros = capture.graph_mut_for_test().introductions_mut_for_test();
        *plan_index_local_clause_mut(intros, cand_a_record, cand_a_ordinal) =
            semantic.clone().into_boxed_slice();
        *plan_index_local_clause_mut(intros, cand_b_record, cand_b_ordinal) =
            semantic.into_boxed_slice();
    }
    plan_order_damage_clause_body(&mut capture, break_row);
    assert!(
        break_row > cand_b,
        "the refusing row must capture after the ambiguity"
    );
    plan_index_settle(&mut capture, &census);
    let (actual, reference) = plan_order_resolve_root_pair(&capture, &second, &control, &census);
    assert_eq!(
        actual, reference,
        "the root tier diverges from the frozen reference"
    );
    match &actual {
        Err(RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::InvalidRecipe,
        ))) => {}
        other => panic!("the ambiguity must be reported, not the refusal: {other:?}"),
    }
    let _ = ClauseDiscovery::RootConsequence;
}

/// F9. Root tier: a body refusal on a row whose artifact is outside the
/// Unit's ancestry and not local is dropped by the membership filter, so
/// the in-ancestry match still resolves the occurrence.
#[test]
fn replay_plan_root_out_of_ancestry_refusal_is_ignored() {
    use super::super::super::replay_plan::ClauseDiscovery;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (unit_row, cand_a, _, _) = plan_order_root_rows(&mut capture, &census, &control);
    let (cand_record, cand_ordinal) = (
        capture.graph().clauses()[cand_a].record,
        capture.graph().clauses()[cand_a].ordinal,
    );
    let unit_artifact = capture.graph().clauses()[unit_row].artifact;
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_a, ArtifactId::LOCAL);
    let semantic: Vec<Lit> = emission.semantic().to_vec();
    {
        let intros = capture.graph_mut_for_test().introductions_mut_for_test();
        *plan_index_local_clause_mut(intros, cand_record, cand_ordinal) =
            semantic.into_boxed_slice();
    }
    assert!(
        !emission.ancestry_contains(unit_artifact),
        "the damaged row must sit outside the Unit's ancestry"
    );
    plan_order_damage_clause_body(&mut capture, unit_row);
    plan_index_settle(&mut capture, &census);
    let (actual, reference) = plan_order_resolve_root_pair(&capture, &second, &control, &census);
    assert_eq!(
        actual, reference,
        "the root tier diverges from the frozen reference"
    );
    assert!(
        matches!(actual, Ok(Some((_, ClauseDiscovery::RootConsequence, _)))),
        "the out-of-ancestry refusal must not be reported: {actual:?}"
    );
}

/// F10. Root tier: a body-equal row outside the Unit's ancestry and not
/// local is not chosen; the in-ancestry body-equal row resolves the
/// occurrence instead.
#[test]
fn replay_plan_root_out_of_ancestry_match_is_not_chosen() {
    use super::super::super::replay_plan::ClauseDiscovery;
    use super::super::super::replay_plan::ClauseOrigin;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (unit_row, cand_a, _, _) = plan_order_root_rows(&mut capture, &census, &control);
    let (unit_record, unit_ordinal, unit_artifact) = (
        capture.graph().clauses()[unit_row].record,
        capture.graph().clauses()[unit_row].ordinal,
        capture.graph().clauses()[unit_row].artifact,
    );
    let (cand_record, cand_ordinal) = (
        capture.graph().clauses()[cand_a].record,
        capture.graph().clauses()[cand_a].ordinal,
    );
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(cand_a, ArtifactId::LOCAL);
    let semantic: Vec<Lit> = emission.semantic().to_vec();
    let intros = capture.graph_mut_for_test().introductions_mut_for_test();
    *plan_index_local_clause_mut(intros, cand_record, cand_ordinal) =
        semantic.clone().into_boxed_slice();
    *plan_index_local_clause_mut(intros, unit_record, unit_ordinal) = semantic.into_boxed_slice();
    assert!(
        !emission.ancestry_contains(unit_artifact),
        "the body-equal row must sit outside the Unit's ancestry"
    );
    plan_index_settle(&mut capture, &census);
    let (actual, reference) = plan_order_resolve_root_pair(&capture, &second, &control, &census);
    assert_eq!(
        actual, reference,
        "the root tier diverges from the frozen reference"
    );
    let cand_origin = ClauseOrigin {
        record: cand_record,
        ordinal: cand_ordinal,
    };
    match actual {
        Ok(Some((origin, discovery, _))) => {
            assert_eq!(
                discovery,
                ClauseDiscovery::RootConsequence,
                "the in-ancestry row must resolve as a root consequence"
            );
            assert_eq!(origin, cand_origin, "the in-ancestry row must be chosen");
        }
        other => panic!("the in-ancestry row must be chosen: {other:?}"),
    }
}

/// F6. The local tier's event selection. One normalization event with a
/// local source and a non-local Simplified outcome, and one with a
/// local source and a non-Simplified outcome: both are visited exactly
/// as the reference visits them, and the non-local event is not.
#[test]
fn replay_plan_local_event_selection_visits_local_source_events_in_every_outcome() {
    use super::super::super::replay_plan::NeededRecords;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        Duration::ZERO
    });
    let (mut capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let local_ctx = capture
        .graph()
        .local_context()
        .expect("a local context is recorded");
    let (local_rows, match_index, _) = plan_index_local_roles(&capture, &census, &control);
    let (target_source, target, _) = census
        .planning_records()
        .find(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .expect("a local emission is present");
    let target_artifact = target.artifact();
    let (_, _, _, view) = census.planning_context();
    let project_set = |body: &[Lit]| -> FxHashSet<Lit> {
        body.iter()
            .copied()
            .filter(|literal| !view.is_selector(literal.var()))
            .collect()
    };
    let raw_set = project_set(target.raw());
    let events = capture.graph().normalizations();
    let is_local_source = |event: &crate::engine::sat::certificate::RootNormalization| {
        event.source_artifact.is_local() || event.source_artifact == local_ctx
    };
    // The kind-1 event: local source, non-local Simplified outcome, and
    // an output matching the target's raw body (so its row walk counts).
    let kind1 = events
        .iter()
        .position(|event| {
            is_local_source(event)
                && matches!(
                    event.outcome,
                    RootNormalizationOutcome::Simplified(id) if id != target_artifact
                )
                && project_set(&event.output) == raw_set
        })
        .expect("a local-source Simplified event matches the target's raw body");
    // The kind-2 event: local source, non-Simplified outcome (made by
    // the mutation below).
    let kind2 = (0..events.len())
        .find(|&index| index != kind1 && is_local_source(&events[index]))
        .expect("a second local-source event is captured");
    let nonlocal = events.iter().position(|event| !is_local_source(event));

    // The matching local row no longer matches, so the local tier misses
    // and the event walk is reached; the kind-2 event loses its
    // Simplified outcome.
    let (_, match_record, match_ordinal) = local_rows[match_index];
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        match_record,
        match_ordinal,
    ) = vec![Var(1000).pos(), Var(1001).neg()].into_boxed_slice();
    capture.graph_mut_for_test().normalizations_mut_for_test()[kind2].outcome =
        RootNormalizationOutcome::Tautology;
    plan_index_settle(&mut capture, &census);

    let graph = capture.graph();
    let bindings = reference_bindings(graph, &control).expect("the reference bindings build");
    let index_ticks = graph.introductions().len()
        + graph.links().len()
        + graph.clauses().len()
        + graph.normalizations().len();
    let local_rows_n = graph
        .clauses()
        .iter()
        .filter(|clause| clause.artifact.is_local() || clause.artifact == local_ctx)
        .count();
    assert!(
        local_rows_n >= 3,
        "the local build needs at least three rows: {local_rows_n}"
    );
    let visited = (0..graph.normalizations().len()).filter(|&index| {
        let event = &graph.normalizations()[index];
        matches!(
            event.outcome,
            RootNormalizationOutcome::Simplified(id) if id == target_artifact
        ) || (target_artifact.is_local()
            && (event.source_artifact.is_local() || event.source_artifact == local_ctx))
    });
    let visited: Vec<usize> = visited.collect();
    assert!(
        visited.contains(&kind1),
        "the local-source Simplified event must be visited"
    );
    assert!(
        visited.contains(&kind2),
        "the local-source non-Simplified event must be visited"
    );
    if let Some(nonlocal) = nonlocal {
        assert!(
            !visited.contains(&nonlocal),
            "the non-local-source event must not be visited"
        );
    }
    let _row_walks = visited
        .iter()
        .filter(|&&index| {
            let event = &graph.normalizations()[index];
            matches!(
                event.outcome,
                RootNormalizationOutcome::Simplified(id) if id == target_artifact
            ) || (target_artifact.is_local()
                && (event.source_artifact.is_local() || event.source_artifact == local_ctx))
        })
        .filter(|&&index| project_set(&graph.normalizations()[index].output) == raw_set)
        .map(|&index| {
            graph
                .clauses()
                .iter()
                .filter(|clause| clause.artifact == graph.normalizations()[index].source_artifact)
                .count()
        })
        .sum::<usize>();

    let records: Vec<_> = census.planning_records().collect();
    let base = ticks.get();
    for (i, (source, emission, administrative)) in records.iter().enumerate() {
        if *administrative {
            continue;
        }
        let t0 = ticks.get();
        let actual =
            NeededRecords::resolve_for_test(graph, &second, &counting, *source, emission, view);
        let cost = ticks.get() - t0;
        let mut stats = ReferenceCounters::default();
        let reference = reference_resolve(
            graph, &control, &bindings, *source, emission, view, &mut stats,
        );
        assert_eq!(
            actual, reference,
            "occurrence {i} diverges from the frozen reference"
        );
        if *source == target_source {
            let exact_rows = graph
                .clauses()
                .iter()
                .filter(|clause| clause.artifact == target_artifact)
                .count();
            let expected = index_ticks
                + 1
                + exact_rows
                + 1
                + local_rows_n
                + graph.clauses().len()
                + graph.normalizations().len()
                + visited.len();
            assert_eq!(
                cost, expected,
                "occurrence {i} visits the local index and events exactly once each (cost={cost})"
            );
            assert!(
                matches!(actual, Ok(None)),
                "the target occurrence must miss every tier: {actual:?}"
            );
            assert_eq!(
                stats.normalization_events as usize,
                graph.normalizations().len(),
                "the reference visits every event"
            );
            let reference_row_walks = graph
                .normalizations()
                .iter()
                .filter(|event| {
                    matches!(
                        event.outcome,
                        RootNormalizationOutcome::Simplified(id) if id == target_artifact
                    ) || (target_artifact.is_local()
                        && (event.source_artifact.is_local() || event.source_artifact == local_ctx))
                        && project_set(&event.output) == raw_set
                })
                .count();
            assert_eq!(
                stats.normalization_clauses as usize,
                reference_row_walks * graph.clauses().len(),
                "the reference walks every clause for each linked matching event"
            );
            assert_eq!(
                stats.exact_clauses as usize,
                graph.clauses().len(),
                "the reference walks every clause in the exact tier"
            );
            assert_eq!(
                stats.local_clauses as usize,
                graph.clauses().len(),
                "the reference walks every clause in the local tier"
            );
            assert_eq!(stats.transient_links, 0, "the capture carries no links");
            assert_eq!(
                stats.root_clauses, 0,
                "the target occurrence carries no root tier"
            );
        }
        if matches!(
            source,
            crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
        ) {
            let unit_rows = graph
                .clauses()
                .iter()
                .filter(|clause| clause.artifact == emission.artifact())
                .count();
            assert_eq!(
                cost,
                index_ticks + 1 + unit_rows,
                "the Unit occurrence builds the index once and walks its own artifact once"
            );
        }
    }
    assert!(base < ticks.get(), "the plan polled at least once");
}

/// F7. A stop latched while the LOCAL index is being built is reported
/// as that stop within one element; the existing stop test latches
/// before that build is reached.
#[test]
fn replay_plan_reports_a_stop_latched_inside_the_local_index_build() {
    use super::super::super::replay_plan::NeededRecords;
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };

    // Unstopped fixture: the target local occurrence resolves through
    // the local tier, so its build happens inside the resolve, not the
    // plan build.
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let graph = capture.graph();
    let local_ctx = graph.local_context().expect("a local context is recorded");
    let local_rows_n = graph
        .clauses()
        .iter()
        .filter(|clause| clause.artifact.is_local() || clause.artifact == local_ctx)
        .count();
    assert!(
        local_rows_n >= 4,
        "the local build needs at least four rows: {local_rows_n}"
    );
    let (target_source, target, _) = census
        .planning_records()
        .find(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .expect("a local emission is present");
    let (_, _, _, view) = census.planning_context();
    let bindings = reference_bindings(graph, &control).expect("the reference bindings build");
    let reference = reference_resolve(
        graph,
        &control,
        &bindings,
        target_source,
        target,
        view,
        &mut ReferenceCounters::default(),
    );
    assert!(
        matches!(reference, Ok(Some((_, ClauseDiscovery::Local, _)))),
        "the local occurrence must resolve through the local tier: {reference:?}"
    );

    // Latched fixture: a fresh closure drives the same occurrence; the
    // latch fires on a row poll inside the local index build, past the
    // build's entry poll and before its last row.
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let stop_at = Rc::new(Cell::new(None));
    let stop_cell = Rc::clone(&stop_at);
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        if stop_cell.get().is_some_and(|at| n >= at) {
            Duration::from_secs(1)
        } else {
            Duration::ZERO
        }
    });
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    let census = solver.checked_occurrences(&second).unwrap();
    let base = ticks.get();
    let (_, _, _, view) = census.planning_context();
    let index_ticks =
        graph.introductions().len() + graph.links().len() + graph.normalizations().len();
    let stop = base + index_ticks + 2 + local_rows_n / 2;
    stop_at.set(Some(stop));
    let result = NeededRecords::resolve_for_test(
        capture.graph(),
        &second,
        &counting,
        target_source,
        target,
        view,
    );
    let delta = ticks.get() - base;
    assert!(
        matches!(
            result,
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                StopReason::TimedOut
            )))
        ),
        "a stop latched inside the local build must be reported as that stop: {result:?}"
    );
    assert!(
        stop - base <= delta && delta <= stop - base + 1,
        "the stop must be reported within one element of the latch (delta={} stop={})",
        delta,
        stop
    );
    assert!(
        delta >= index_ticks + 3,
        "the stop must land past the index build and the tier entry polls (delta={delta})"
    );
    assert!(
        delta <= index_ticks + 2 + local_rows_n,
        "the stop must land inside the local build (delta={delta} rows={local_rows_n})"
    );
}

/// The body-index builds are bounded by the clause count, not the
/// occurrence count: on a capture whose occurrences span several
/// non-local artifacts, the exact index is built once per artifact and the
/// local index once per plan, and the clause rows walked while building
/// are at most a small constant times the clauses plus occurrences.
#[test]
fn replay_plan_index_builds_are_bounded_by_clauses_and_occurrences() {
    use super::super::super::replay_plan::build_meter;

    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).expect("the dag builds");
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver
        .checked_occurrences(&second)
        .expect("the census builds");
    let graph = capture.graph();

    let clauses = graph.clauses().len();
    let links = graph.links().len();
    let events = graph.normalizations().len();
    let occurrences = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .count();
    let mut artifacts = std::collections::HashSet::new();
    for (_, emission, administrative) in census.planning_records() {
        if !administrative {
            artifacts.insert(emission.artifact());
        }
    }
    let exact_expected = artifacts.len();

    build_meter::reset();
    let plan = ReplayPlan::build(&capture, &census).expect("the plan builds");
    let _ = plan.occurrences.len();

    let builds = build_meter::builds();
    let elements = build_meter::elements();
    eprintln!(
        "PLAN-COMPLEXITY clauses={clauses} links={links} events={events} occurrences={occurrences} exact_expected={exact_expected} builds={builds} elements={elements}"
    );
    assert!(
        builds <= exact_expected + 1,
        "the exact index is shared per artifact and the local index per plan, never per occurrence: builds={builds} artifacts={exact_expected}"
    );
    assert!(
        builds >= exact_expected,
        "every artifact's exact index is built at least once, so the counter cannot undercount: builds={builds} artifacts={exact_expected}"
    );
    assert!(
        elements <= 4 * (clauses as u64 + links as u64 + events as u64 + occurrences as u64),
        "index building visits each row at most a small constant number of times: elements={elements} clauses={clauses} links={links} events={events} occurrences={occurrences}"
    );
}

/// Sums the row visits the frozen reference makes across every planning
/// occurrence: each tier's counter is incremented once per clause, event or
/// link row the old scan inspects, so the total is the old discovery's work.
fn reference_row_visits(
    graph: &StructuralCapture,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> u64 {
    let (_, _, _, view) = census.planning_context();
    let bindings = reference_bindings(graph, control).expect("the reference bindings build");
    let mut stats = ReferenceCounters::default();
    for (source, emission, administrative) in census.planning_records() {
        if administrative {
            continue;
        }
        let _ = reference_resolve(
            graph, control, &bindings, source, emission, view, &mut stats,
        );
    }
    stats.exact_clauses
        + stats.local_clauses
        + stats.normalization_events
        + stats.normalization_clauses
        + stats.transient_links
        + stats.root_clauses
        + stats.root_links
}

/// Builds one item-1 shape at a small size, indexes it with the planner and
/// scans it with the frozen reference, and returns both row-visit counts
/// against the same bound.
fn shape_complexity(shape: &str, units: usize) -> (u64, u64, u64, u64, u64, u64) {
    use super::super::super::replay_plan::build_meter;
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let measure = |capture: &CaptureCarrier,
                   census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
                   control: &CheckControl|
     -> (u64, u64, u64, u64, u64, u64) {
        build_meter::reset();
        let plan = ReplayPlan::build(capture, census).expect("the plan builds");
        let _ = plan.occurrences.len();
        let elements = build_meter::elements();
        let ref_visits = reference_row_visits(capture.graph(), census, control);
        (
            elements,
            ref_visits,
            capture.graph().clauses().len() as u64,
            capture.graph().links().len() as u64,
            capture.graph().normalizations().len() as u64,
            census
                .planning_records()
                .filter(|(_, _, administrative)| !administrative)
                .count() as u64,
        )
    };
    match shape {
        "root" => {
            let mut script = String::from("(set-logic QF_UF)");
            for index in 0..units {
                script.push_str(&format!("(declare-const u{index} Bool)(assert u{index})"));
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_sat_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let census = solver.checked_occurrences(&second).unwrap();
            let unit_artifact = census
                .planning_records()
                .find(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Unit { .. }))
                .map(|(_, emission, _)| emission.artifact())
                .expect("a unit occurrence exists");
            let unit_rows: Vec<usize> = capture
                .graph()
                .clauses()
                .iter()
                .enumerate()
                .filter(|(_, clause)| clause.artifact == unit_artifact)
                .map(|(index, _)| index)
                .collect();
            for index in unit_rows {
                capture
                    .graph_mut_for_test()
                    .set_clause_artifact_to(index, ArtifactId::LOCAL);
            }
            for event in capture.graph_mut_for_test().normalizations_mut_for_test() {
                event.outcome = RootNormalizationOutcome::Tautology;
            }
            capture.reseal_counts_for_test();
            measure(&capture, &census, &control)
        }
        "norm" => {
            let mut script = String::from("(set-logic QF_UF)");
            for index in 0..units {
                script.push_str(&format!(
                    "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)"
                ));
                script.push_str(&format!("(assert (xor (not p{index}) q{index} r{index}))"));
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_sat_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (mut capture, mut solver) = replay_pair(owner, &second, &control);
            let metadata = ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_snapshot(
                    second.assertions().iter().map(|assertion| assertion.id),
                    &second,
                )
                .unwrap(),
                ValidityContext::Local,
            )
            .unwrap();
            let source = solver.admit_replay_artifact_for_test(&second, &metadata);
            let census = solver.checked_occurrences(&second).unwrap();
            let before = ReplayPlan::build(&capture, &census).unwrap();
            let local_longs: Vec<usize> = census
                .planning_records()
                .enumerate()
                .filter(|(_, (source, emission, administrative))| {
                    !administrative
                        && emission.artifact().is_local()
                        && matches!(source, CheckedOccurrenceSource::Long { .. })
                })
                .map(|(index, _)| index)
                .collect();
            assert!(!local_longs.is_empty(), "the norm shape has local Longs");
            let mut clause_by_origin: std::collections::HashMap<(usize, usize), usize> =
                std::collections::HashMap::new();
            for (index, clause) in capture.graph().clauses().iter().enumerate() {
                clause_by_origin.insert((clause.record, clause.ordinal as usize), index);
            }
            let mut work: Vec<(usize, Vec<crate::engine::lit::Lit>)> = Vec::new();
            for index in &local_longs {
                let origin = before.occurrences[*index].expect("local Long has an origin");
                let body = match &capture.graph().introductions()[origin.record] {
                    IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                        clauses[origin.ordinal as usize].to_vec()
                    }
                    other => panic!("local gate expected: {other:?}"),
                };
                let clause_index = clause_by_origin
                    .get(&(origin.record, origin.ordinal as usize))
                    .copied()
                    .expect("the local Long row is captured");
                work.push((clause_index, body));
            }
            for (clause_index, _) in &work {
                capture
                    .graph_mut_for_test()
                    .set_clause_artifact_to(*clause_index, source);
            }
            let mut event_by_body: std::collections::HashMap<
                Vec<crate::engine::lit::Lit>,
                Vec<usize>,
            > = std::collections::HashMap::new();
            for (index, event) in capture.graph().normalizations().iter().enumerate() {
                let mut key = event.source.to_vec();
                key.sort_unstable();
                event_by_body.entry(key).or_default().push(index);
            }
            let events_mut = capture.graph_mut_for_test().normalizations_mut_for_test();
            for (_, body) in &work {
                let mut key = body.clone();
                key.sort_unstable();
                let index = event_by_body
                    .get(&key)
                    .and_then(|indices| indices.first())
                    .copied()
                    .expect("a natural event per local Long body is captured");
                events_mut[index].source_artifact = source;
                events_mut[index].outcome = RootNormalizationOutcome::Simplified(ArtifactId::LOCAL);
            }
            capture
                .graph_mut_for_test()
                .capture_artifact(source, census.planning_context().2, &mut || control.poll())
                .unwrap();
            capture.reseal_counts_for_test();
            measure(&capture, &census, &control)
        }
        "transient" => {
            let mut script = String::from(
                "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))",
            );
            for _ in 0..units {
                script.push_str("(push 1)(assert (not (= (f a) (f b))))");
            }
            script.push_str("(check-sat)");
            let (mut session, first, control) = prepared_script(&script);
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_search_owner(&first, &control, &dag, false);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let (capture, mut solver) = replay_pair(owner, &second, &control);
            let census = solver.checked_occurrences(&second).unwrap();
            measure(&capture, &census, &control)
        }
        other => panic!("unknown shape {other}"),
    }
}

#[test]
fn replay_plan_three_shape_index_builds_are_bounded_and_the_reference_exceeds() {
    let units = 300;
    for shape in ["root", "norm", "transient"] {
        let (elements, ref_visits, clauses, links, events, occurrences) =
            shape_complexity(shape, units);
        let bound = 4 * (clauses + links + events + occurrences);
        eprintln!(
            "PLAN-COMPLEXITY shape={shape} units={units} clauses={clauses} links={links} events={events} occurrences={occurrences} index_elements={elements} reference_visits={ref_visits} bound={bound}"
        );
        assert!(
            elements <= bound,
            "{shape}: the indexed build must stay linear: elements={elements} bound={bound}"
        );
        assert!(
            ref_visits > bound,
            "{shape}: the frozen reference must exceed the linear bound to prove the change pays: visits={ref_visits} bound={bound}"
        );
    }
}

#[test]
fn replay_plan_a_second_view_on_one_closure_refuses() {
    use super::super::super::replay_plan::NeededRecords;
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = census
        .planning_records()
        .position(|(source, _, _)| {
            matches!(
                source,
                crate::engine::sat::retained::CheckedOccurrenceSource::Unit { .. }
            )
        })
        .unwrap();
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let origin = before.occurrences[ordinal].unwrap();
    let clause_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(clause_index, ArtifactId::LOCAL);
    capture.graph_mut_for_test().clear_normalizations_for_test();
    capture.reseal_counts_for_test();
    let (_, _, _, view) = census.planning_context();
    let actual = NeededRecords::resolve_poisoned_view_for_test(
        capture.graph(),
        &second,
        &control,
        source,
        emission,
        view,
    );
    assert!(
        matches!(
            actual,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
            ))
        ),
        "a second view on one closure must refuse: {actual:?}"
    );
}

/// The exact and local lookups project the emission's own inspected
/// semantic body before consulting the first-refusal; that projection is
/// a checked precondition (its body carries no positive selector literal),
/// so driving every occurrence through one closure must not trip it.
#[test]
fn replay_plan_semantic_body_projection_is_a_checked_precondition() {
    use super::super::super::replay_plan::NeededRecords;
    use crate::engine::sat::retained::{CheckedOccurrenceSource, InspectedRawEmission};
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).expect("the dag builds");
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver
        .checked_occurrences(&second)
        .expect("the census builds");
    let occurrences: Vec<(CheckedOccurrenceSource, &InspectedRawEmission)> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .map(|(source, emission, _)| (source, &**emission))
        .collect();
    assert!(!occurrences.is_empty(), "the capture must have occurrences");
    let (_, _, _, view) = census.planning_context();
    // Driving every occurrence through one closure projects each emission's
    // own semantic body; a failing projection would trip the checked
    // precondition in the exact and local lookups.
    let _ = NeededRecords::resolve_sequence_for_test(
        capture.graph(),
        &second,
        &control,
        &occurrences,
        view,
    )
    .expect("the replay index builds");
}

fn normalization_order_case(refusal_first: bool, source_key: bool) {
    normalization_differential_case(refusal_first, source_key, None);
}

fn normalization_differential_case(refusal_first: bool, source_key: bool, seed: Option<u64>) {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([second.assertions()[0].id], &second).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let source_artifact = solver.admit_replay_artifact_for_test(&second, &metadata);
    let other_artifact = capture
        .graph()
        .clauses()
        .iter()
        .map(|clause| clause.artifact)
        .find(|artifact| {
            !artifact.is_local()
                && *artifact != source_artifact
                && Some(*artifact) != capture.graph().local_context()
        })
        .unwrap();
    assert_ne!(source_artifact, other_artifact);
    let census = solver.checked_occurrences(&second).unwrap();
    let (ordinal, local, match_index) = plan_order_xor_local_roles(&capture, &census, &control);
    let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
    let (_, _, _, view) = census.planning_context();
    let semantic = emission.semantic().to_vec();
    let raw = emission.raw().to_vec();
    let matching = local[match_index];
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(matching.0, source_artifact);
    let donor = local
        .iter()
        .copied()
        .find(|row| row.1 != matching.1)
        .unwrap();
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        donor.1,
        donor.2,
    ) = semantic.clone().into_boxed_slice();
    capture.graph_mut_for_test().set_clause_artifact_to(
        donor.0,
        if source_key {
            other_artifact
        } else {
            source_artifact
        },
    );
    let events = capture.graph_mut_for_test().normalizations_mut_for_test();
    assert!(events.len() >= 2);
    for event in events.iter_mut() {
        event.source_artifact = source_artifact;
        event.outcome = RootNormalizationOutcome::Tautology;
    }
    let match_event = usize::from(refusal_first);
    let refusal_event = usize::from(!refusal_first);
    events[match_event].source = semantic.clone().into_boxed_slice();
    events[match_event].output = raw.clone().into_boxed_slice();
    events[match_event].outcome = RootNormalizationOutcome::Simplified(emission.artifact());
    if !source_key {
        let selector = view.activation()[0].var().pos();
        events[refusal_event].output = vec![selector].into_boxed_slice();
        events[refusal_event].outcome = RootNormalizationOutcome::Simplified(emission.artifact());
        assert!(events.len() >= 3);
        events[2].output = vec![selector].into_boxed_slice();
        events[2].outcome = RootNormalizationOutcome::Simplified(emission.artifact());
    }
    if let Some(mut state) = seed {
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as usize
        };
        let selector = view.activation()[0].var().pos();
        for event in capture.graph_mut_for_test().normalizations_mut_for_test() {
            event.source_artifact = if next() % 2 == 0 {
                source_artifact
            } else {
                other_artifact
            };
            event.outcome = match next() % 3 {
                0 => RootNormalizationOutcome::Simplified(emission.artifact()),
                1 => RootNormalizationOutcome::Simplified(other_artifact),
                _ => RootNormalizationOutcome::Tautology,
            };
            event.output = match next() % 3 {
                0 => raw.clone().into_boxed_slice(),
                1 => Box::default(),
                _ => vec![selector].into_boxed_slice(),
            };
            event.source = match next() % 3 {
                0 => semantic.clone().into_boxed_slice(),
                1 => Box::default(),
                _ => vec![selector].into_boxed_slice(),
            };
        }
        let rows = capture.graph_mut_for_test().clauses_mut_for_test();
        for i in (1..rows.len()).rev() {
            let j = next() % (i + 1);
            rows.swap(i, j);
        }
        if next() % 2 == 0 {
            let row = capture
                .graph()
                .clauses()
                .iter()
                .position(|row| row.artifact == source_artifact)
                .unwrap();
            plan_order_damage_clause_body(&mut capture, row);
        }
    }
    let graph = capture.graph();
    let bindings = reference_bindings(graph, &control).unwrap();
    let actual = NeededRecords::resolve_for_test(graph, &second, &control, source, emission, view);
    let reference = reference_resolve(
        graph,
        &control,
        &bindings,
        source,
        emission,
        view,
        &mut ReferenceCounters::default(),
    );
    assert_eq!(actual, reference);
    let (all_occurrences, all_counts) =
        assert_every_fixture_occurrence_matches_reference(&capture, &census, &control);
    eprintln!("NORMALIZATION-ALL-ORACLE seed={seed:?} occurrences={all_occurrences} counts={all_counts:?} disagreements=0");
    if seed.is_some() {
        return;
    }
    if source_key {
        assert_eq!(
            actual.unwrap().unwrap().0,
            ClauseOrigin {
                record: matching.1,
                ordinal: matching.2
            }
        );
    } else {
        assert_eq!(
            actual,
            Err(if refusal_first {
                plan_order_missing_refusal()
            } else {
                plan_order_ambiguous_refusal()
            })
        );
    }
}

#[test]
fn replay_plan_normalization_refusal_before_ambiguity_preserves_row_order() {
    normalization_order_case(true, false);
}

#[test]
fn replay_plan_normalization_ambiguity_before_refusal_preserves_row_order() {
    normalization_order_case(false, false);
}

#[test]
fn replay_plan_normalization_equal_bodies_keep_the_source_artifact_key() {
    normalization_order_case(false, true);
}

#[test]
fn replay_plan_repeated_view_validation_reads_activation_once() {
    use super::super::super::replay_plan::build_meter;
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (source, emission, _) = census
        .planning_records()
        .find(|(_, _, administrative)| !administrative)
        .unwrap();
    let (_, _, _, view) = census.planning_context();
    let occurrences = vec![(source, &**emission); 1000];
    build_meter::reset();
    let results = NeededRecords::resolve_sequence_for_test(
        capture.graph(),
        &second,
        &control,
        &occurrences,
        view,
    )
    .unwrap();
    assert!(results.iter().all(|result| result == &results[0]));
    assert_eq!(build_meter::view_elements(), view.activation().len());
}

#[test]
fn replay_plan_root_clause_precedes_a_same_origin_link() {
    use super::super::super::structural_capture::{CapturedLiteral, CapturedTransientLink};
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, emission, _) = census.planning_records().next().unwrap();
    let (_, candidate, _, _) = plan_order_root_rows(&mut capture, &census, &control);
    let record = capture.graph().clauses()[candidate].record;
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(candidate, ArtifactId::LOCAL);
    capture
        .graph_mut_for_test()
        .set_clause_ordinal_to(candidate, 0);
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        record,
        0,
    ) = emission.semantic().into();
    assert!(emission.semantic().iter().all(|lit| lit.var() != Var(1000)));
    let other_record = capture.graph().introductions().len();
    capture.graph_mut_for_test().insert_introduction_for_test(
        other_record,
        IntroductionRecipe::TrustedLearned {
            clause: vec![CapturedLiteral {
                atom: CapturedAtom::SatVariable(Var(1000)),
                positive: true,
            }]
            .into_boxed_slice(),
            scope: None,
        },
    );
    // Only the chosen clause and its link match this body, so their order
    // exercises the transition from a single indexed row to multiple rows.
    for position in 0..capture.graph().clauses().len() {
        if position != candidate {
            capture
                .graph_mut_for_test()
                .set_clause_record_to(position, other_record);
            capture
                .graph_mut_for_test()
                .set_clause_ordinal_to(position, 0);
        }
    }
    assert!(emission.ancestry_contains(emission.artifact()));
    let handle = capture.graph().step_of_record(record).unwrap();
    capture
        .graph_mut_for_test()
        .push_link_for_test(CapturedTransientLink {
            artifact: emission.artifact(),
            handle,
            record,
            target: TransientLinkTarget::Clause(Box::default()),
        });
    let (actual, reference) = plan_order_resolve_root_pair(&capture, &second, &control, &census);
    assert_eq!(actual, reference);
    assert_eq!(
        actual.unwrap(),
        Some((
            ClauseOrigin { record, ordinal: 0 },
            ClauseDiscovery::RootConsequence,
            vec![ArtifactId::LOCAL]
        ))
    );
}

#[test]
#[ignore]
fn replay_plan_transient_lookup_counts_growing_bodies_and_links() {
    use super::super::super::replay_plan::build_meter;
    use super::super::super::structural_capture::CapturedTransientLink;
    for units in [32, 64] {
        let mut script = String::from("(set-logic QF_UF)");
        for index in 0..units {
            script.push_str(&format!(
                "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)(assert (xor (not p{index}) q{index} r{index}))"
            ));
        }
        script.push_str("(check-sat)");
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_snapshot(
                second.assertions().iter().map(|assertion| assertion.id),
                &second,
            )
            .unwrap(),
            ValidityContext::Local,
        )
        .unwrap();
        let source_artifact = solver.admit_replay_artifact_for_test(&second, &metadata);
        let census = solver.checked_occurrences(&second).unwrap();
        let original = ReplayPlan::build(&capture, &census).unwrap();
        let targets: Vec<_> = census
            .planning_records()
            .enumerate()
            .filter(|(_, (source, emission, administrative))| {
                !administrative
                    && emission.artifact().is_local()
                    && matches!(source, CheckedOccurrenceSource::Long { .. })
            })
            .map(|(index, (source, emission, _))| {
                (
                    index,
                    source,
                    emission,
                    original.occurrences[index].unwrap(),
                )
            })
            .collect();
        let distinct: std::collections::HashSet<_> = targets
            .iter()
            .map(|(_, _, emission, _)| canonical_clause(emission.semantic()))
            .collect();
        assert_eq!(targets.len(), 8 * units);
        assert_eq!(distinct.len(), targets.len());
        let local_rows: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .filter(|(_, clause)| {
                clause.artifact.is_local()
                    || Some(clause.artifact) == capture.graph().local_context()
            })
            .map(|(index, _)| index)
            .collect();
        for index in local_rows {
            capture
                .graph_mut_for_test()
                .set_clause_artifact_to(index, source_artifact);
        }
        capture.graph_mut_for_test().clear_normalizations_for_test();
        // These synthetic lookup rows use real, distinct census bodies. They
        // exercise discovery, without claiming to be a checker-audited capture.
        for (_, _, emission, origin) in &targets {
            let handle = capture.graph().step_of_record(origin.record).unwrap();
            let mut recipe = capture.graph().introductions()[origin.record].clone();
            match &mut recipe {
                IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                    *clauses = vec![emission.semantic().into()].into_boxed_slice();
                }
                other => panic!("a local gate body is required: {other:?}"),
            }
            let record = capture.graph().introductions().len();
            capture
                .graph_mut_for_test()
                .insert_introduction_for_test(record, recipe);
            capture
                .graph_mut_for_test()
                .push_link_for_test(CapturedTransientLink {
                    artifact: ArtifactId::LOCAL,
                    handle,
                    record,
                    target: TransientLinkTarget::Clause(emission.raw().into()),
                });
        }
        let inputs: Vec<_> = targets
            .iter()
            .map(|(_, source, emission, _)| (*source, &***emission))
            .collect();
        let (snapshot, _, _, view) = census.planning_context();
        build_meter::reset();
        let start = std::time::Instant::now();
        let results = NeededRecords::resolve_sequence_for_test(
            capture.graph(),
            snapshot,
            &control,
            &inputs,
            view,
        )
        .unwrap();
        let nanos = start.elapsed().as_nanos();
        let visits = build_meter::transient_rows();
        let links = capture.graph().links().len();
        assert_eq!(links, inputs.len());
        assert_eq!(visits, links);
        let bindings = reference_bindings(capture.graph(), &control).unwrap();
        for ((_, source, emission, _), actual) in targets.iter().zip(&results) {
            assert!(matches!(
                actual,
                Ok(Some((_, ClauseDiscovery::Transient, _)))
            ));
            let reference = reference_resolve(
                capture.graph(),
                &control,
                &bindings,
                *source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            );
            assert_eq!(*actual, reference);
        }
        eprintln!(
            "TRANSIENT-GROWTH units={units} distinct_bodies={} occurrences={} clauses={} events={} links={links} row_visits={visits} visits_per_body={} discovery_ns={nanos} disagreements=0",
            distinct.len(), inputs.len(), capture.graph().clauses().len(),
            capture.graph().normalizations().len(), visits / distinct.len(),
        );
    }
}

#[test]
fn replay_plan_local_event_lookup_is_amortized_over_real_local_occurrences() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (mut session, first, control) = prepared_script(PLAN_INDEX_SCOPED);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (local, matching, _) = plan_index_local_roles(&capture, &census, &control);
    let (source, emission, _) = census
        .planning_records()
        .find(|(_, emission, administrative)| !administrative && emission.artifact().is_local())
        .unwrap();
    *plan_index_local_clause_mut(
        capture.graph_mut_for_test().introductions_mut_for_test(),
        local[matching].1,
        local[matching].2,
    ) = Box::default();
    let graph = capture.graph();
    let (_, _, _, view) = census.planning_context();
    let bindings = reference_bindings(graph, &control).unwrap();
    let mut stats = ReferenceCounters::default();
    let reference = reference_resolve(
        graph, &control, &bindings, source, emission, view, &mut stats,
    );
    assert_eq!(reference, Ok(None));
    let ticks = Rc::new(Cell::new(0));
    let clock = Rc::clone(&ticks);
    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        ..Default::default()
    };
    let counting = CheckControl::with_test_clock(&limits, move || {
        clock.set(clock.get() + 1);
        Duration::ZERO
    });
    let repeats = 1000;
    let occurrences = vec![(source, &**emission); repeats];
    let results =
        NeededRecords::resolve_sequence_for_test(graph, &second, &counting, &occurrences, view)
            .unwrap();
    assert!(results.iter().all(|result| result == &reference));
    let table_rows = graph.introductions().len()
        + graph.clauses().len()
        + graph.links().len()
        + graph.normalizations().len();
    assert!(
        ticks.get() <= 3 * table_rows + 3 * repeats,
        "each event is indexed once and each occurrence performs bounded lookups: {}",
        ticks.get()
    );
    eprintln!(
        "LOCAL-EVENT-COST events={} reference_visits_per_occ={} indexed_polls={} repeats={repeats}",
        graph.normalizations().len(),
        stats.normalization_events,
        ticks.get()
    );
}

#[test]
fn replay_plan_normalization_ordering_matches_the_reference_over_randomized_rows() {
    for case in 1..=256u64 {
        normalization_differential_case(
            case % 2 == 0,
            case % 3 == 0,
            Some(case.wrapping_mul(0x9e3779b97f4a7c15)),
        );
    }
    eprintln!("PLAN-DIFFERENTIAL cases=256 disagreements=0");
}

#[test]
fn replay_plan_normalization_outcome_artifact_filters_unlinked_refusals() {
    for (linked, stopped) in [(false, false), (true, false), (true, true)] {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_snapshot([second.assertions()[0].id], &second).unwrap(),
            ValidityContext::Local,
        )
        .unwrap();
        let source_artifact = solver.admit_replay_artifact_for_test(&second, &metadata);
        let census = solver.checked_occurrences(&second).unwrap();
        let before = ReplayPlan::build(&capture, &census).unwrap();
        let target_artifact = capture
            .graph()
            .clauses()
            .iter()
            .find(|row| row.source == ClauseSource::OriginalAssertion)
            .unwrap()
            .artifact;
        let ordinal = census
            .planning_records()
            .position(|(source, emission, _)| {
                matches!(source, CheckedOccurrenceSource::Binary { .. })
                    && emission.artifact() == target_artifact
            })
            .unwrap();
        let origin = before.occurrences[ordinal].unwrap();
        let (source, emission, _) = census.planning_records().nth(ordinal).unwrap();
        let (_, _, _, view) = census.planning_context();
        let row = capture
            .graph()
            .clauses()
            .iter()
            .position(|row| row.record == origin.record && row.ordinal == origin.ordinal)
            .unwrap();
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(row, source_artifact);
        let events = capture.graph_mut_for_test().normalizations_mut_for_test();
        for event in events.iter_mut() {
            event.source_artifact = source_artifact;
            event.outcome = RootNormalizationOutcome::Tautology;
        }
        events[0].source_artifact = if linked {
            source_artifact
        } else {
            target_artifact
        };
        events[0].source = emission.semantic().into();
        events[0].output = if linked {
            emission.raw().into()
        } else {
            vec![view.activation()[0].var().pos()].into_boxed_slice()
        };
        events[0].outcome = if linked {
            RootNormalizationOutcome::Simplified(target_artifact)
        } else {
            RootNormalizationOutcome::Tautology
        };
        if !linked {
            // A linked, nonmatching event reaches the index without resolving
            // the query. The earlier tautology must still be excluded.
            assert!(events.len() >= 2);
            events[1].outcome = RootNormalizationOutcome::Simplified(target_artifact);
            events[1].source = Box::default();
            events[1].output = Box::default();
        }
        let graph = capture.graph();
        let actual = if stopped {
            use super::super::super::replay_plan::build_meter;
            use std::time::Duration;
            let limit = graph.clauses().len() as u64
                + graph
                    .clauses()
                    .iter()
                    .filter(|row| row.artifact == target_artifact)
                    .count() as u64;
            let limits = crate::query::CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..Default::default()
            };
            let counting = CheckControl::with_test_clock(&limits, move || {
                if build_meter::builds() >= 2 && build_meter::elements() >= limit {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            });
            build_meter::reset();
            let actual =
                NeededRecords::resolve_for_test(graph, &second, &counting, source, emission, view);
            assert_eq!(
                actual,
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    crate::check_control::StopReason::TimedOut
                )))
            );
            let reference = reference_resolve(
                graph,
                &counting,
                &reference_bindings(graph, &control).unwrap(),
                source,
                emission,
                view,
                &mut ReferenceCounters::default(),
            );
            assert_eq!(actual, reference);
            continue;
        } else {
            NeededRecords::resolve_for_test(graph, &second, &control, source, emission, view)
        };
        let reference = reference_resolve(
            graph,
            &control,
            &reference_bindings(graph, &control).unwrap(),
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(actual, reference);
        if linked {
            assert_eq!(actual.unwrap().unwrap().0, origin);
        } else {
            assert_eq!(actual, Ok(None));
        }
    }
}

#[test]
fn replay_plan_duplicate_pair_and_other_record_match_the_reference_in_both_orders() {
    for third_first in [true, false] {
        let pair = "(push 1)(assert (and (or p q) (or q p)))";
        let third = "(push 1)(assert (or p q))";
        let assertions = format!("{pair}{third}");
        let script = format!(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool){assertions}(check-sat)"
        );
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        assert!(ReplayPlan::build(&capture, &census).is_ok());
        let roots: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .filter_map(|(position, row)| {
                let IntroductionRecipe::Root { clauses, .. } =
                    &capture.graph().introductions()[row.record]
                else {
                    return None;
                };
                Some((
                    position,
                    row.record,
                    row.artifact,
                    clauses.len(),
                    clauses[row.ordinal as usize].to_vec(),
                ))
            })
            .collect();
        assert_eq!(roots.len(), 3);
        let pair_rows: Vec<_> = roots.iter().filter(|row| row.3 == 2).collect();
        let third_row = roots.iter().find(|row| row.3 == 1).unwrap();
        assert_eq!(pair_rows.len(), 2);
        assert_eq!(pair_rows[0].1, pair_rows[1].1);
        assert_ne!(pair_rows[0].1, third_row.1);
        assert!(pair_rows[1].0 < third_row.0);
        let mut expected = pair_rows[0].4.clone();
        expected.sort_unstable();
        for row in &roots {
            let mut body = row.4.clone();
            body.sort_unstable();
            assert_eq!(body, expected);
        }
        let pair_artifact = pair_rows[0].2;
        // Associate the third accepted body with the pair's artifact.
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(third_row.0, pair_artifact);
        if third_first {
            capture
                .graph_mut_for_test()
                .clauses_mut_for_test()
                .swap(third_row.0, pair_rows[0].0);
        }
        let positions: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .filter(|row| row.artifact == pair_artifact)
            .map(|row| row.record)
            .collect();
        assert_eq!(positions.len(), 3);
        assert_eq!(positions[0] == third_row.1, third_first);
        plan_index_settle(&mut capture, &census);
        plan_index_check_fixture(
            &capture,
            &census,
            &control,
            Some(reference_rejected(ReplayIncompatibility::InvalidRecipe)),
        );
    }
}

fn with_growing_transient_capture(
    units: usize,
    run: impl FnOnce(
        &mut CaptureCarrier,
        &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
        &CheckControl,
    ),
) {
    use super::super::super::structural_capture::CapturedTransientLink;
    let mut script = String::from("(set-logic QF_UF)");
    for index in 0..units {
        script.push_str(&format!(
            "(declare-const p{index} Bool)(declare-const q{index} Bool)(declare-const r{index} Bool)(assert (xor (not p{index}) q{index} r{index}))"
        ));
    }
    script.push_str("(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot(
            second.assertions().iter().map(|assertion| assertion.id),
            &second,
        )
        .unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let source_artifact = solver.admit_replay_artifact_for_test(&second, &metadata);
    let census = solver.checked_occurrences(&second).unwrap();
    let original = ReplayPlan::build(&capture, &census).unwrap();
    let targets: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter(|(_, (source, emission, administrative))| {
            !administrative
                && emission.artifact().is_local()
                && matches!(source, CheckedOccurrenceSource::Long { .. })
        })
        .map(|(index, (_, emission, _))| (emission, original.occurrences[index].unwrap()))
        .collect();
    assert_eq!(targets.len(), 8 * units);
    let unit_origins: FxHashSet<_> = census
        .planning_records()
        .enumerate()
        .filter(|(_, (source, _, administrative))| {
            !administrative
                && matches!(
                    source,
                    CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
                )
        })
        .map(|(index, _)| original.occurrences[index].unwrap())
        .collect();
    let local_rows: Vec<_> = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .filter(|(_, clause)| {
            (clause.artifact.is_local() || Some(clause.artifact) == capture.graph().local_context())
                && !unit_origins.contains(&ClauseOrigin {
                    record: clause.record,
                    ordinal: clause.ordinal,
                })
        })
        .map(|(index, _)| index)
        .collect();
    for index in local_rows {
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(index, source_artifact);
    }
    capture.graph_mut_for_test().clear_normalizations_for_test();
    for (emission, origin) in targets {
        let handle = capture.graph().step_of_record(origin.record).unwrap();
        let mut recipe = capture.graph().introductions()[origin.record].clone();
        match &mut recipe {
            IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                *clauses = vec![emission.semantic().into()].into_boxed_slice();
            }
            other => panic!("a local gate body is required: {other:?}"),
        }
        let record = capture.graph().introductions().len();
        capture
            .graph_mut_for_test()
            .insert_introduction_for_test(record, recipe);
        capture
            .graph_mut_for_test()
            .push_link_for_test(CapturedTransientLink {
                artifact: ArtifactId::LOCAL,
                handle,
                record,
                target: TransientLinkTarget::Clause(emission.raw().into()),
            });
    }
    capture
        .graph_mut_for_test()
        .capture_artifact(source_artifact, census.planning_context().2, &mut || {
            control.poll()
        })
        .unwrap();
    capture.reseal_counts_for_test();
    run(&mut capture, &census, &control);
}

fn measure_growing_transient(units: usize, builds: usize, enforce_bound: bool) {
    use super::super::super::replay_plan::build_meter;
    with_growing_transient_capture(units, |capture, census, control| {
        let (snapshot, _, _, view) = census.planning_context();
        let targets: Vec<_> = census
            .planning_records()
            .filter(|(source, emission, administrative)| {
                !administrative
                    && emission.artifact().is_local()
                    && matches!(source, CheckedOccurrenceSource::Long { .. })
            })
            .collect();
        let distinct: FxHashSet<_> = targets
            .iter()
            .map(|(_, emission, _)| canonical_clause(emission.semantic()))
            .collect();
        assert_eq!(distinct.len(), 8 * units);
        let inputs: Vec<_> = targets
            .iter()
            .map(|(source, emission, _)| (*source, &***emission))
            .collect();
        build_meter::reset();
        let start = std::time::Instant::now();
        let results = NeededRecords::resolve_sequence_for_test(
            capture.graph(),
            snapshot,
            control,
            &inputs,
            view,
        )
        .unwrap();
        let discovery_ns = start.elapsed().as_nanos();
        let rows = build_meter::transient_rows();
        let links = capture.graph().links().len();
        assert_eq!(links, inputs.len());
        if enforce_bound {
            assert_eq!(rows, links, "links must be visited once per plan");
        }
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let stride = (inputs.len() / 256).max(1);
        let mut oracle_occurrences = 0;
        for (index, ((source, emission, _), actual)) in targets.iter().zip(&results).enumerate() {
            assert!(matches!(
                actual,
                Ok(Some((_, ClauseDiscovery::Transient, _)))
            ));
            if index % stride == 0 || index + 1 == inputs.len() {
                let reference = reference_resolve(
                    capture.graph(),
                    control,
                    &bindings,
                    *source,
                    emission,
                    view,
                    &mut ReferenceCounters::default(),
                );
                assert_eq!(*actual, reference);
                oracle_occurrences += 1;
            }
        }
        let mut samples = Vec::new();
        let mut counts = [0; 6];
        for _ in 0..builds {
            let start = std::time::Instant::now();
            let plan = ReplayPlan::build(capture, census).unwrap();
            samples.push(start.elapsed().as_nanos());
            for discovery in &plan.discoveries {
                counts[*discovery as usize] += 1;
            }
        }
        samples.sort_unstable();
        let median = samples[samples.len() / 2];
        assert_eq!(
            counts[ClauseDiscovery::Transient as usize],
            inputs.len() * builds
        );
        eprintln!(
            "TRANSIENT-GROWTH units={units} distinct_bodies={} occurrences={} clauses={} events={} links={links} row_visits={rows} visits_per_body={:.6} discovery_ns={discovery_ns} oracle_occurrences={oracle_occurrences} disagreements=0",
            distinct.len(), inputs.len(), capture.graph().clauses().len(),
            capture.graph().normalizations().len(), rows as f64 / inputs.len() as f64,
        );
        eprintln!(
            "PLAN-WHOLE shape=transient units={units} occurrences={} clauses={} events={} links={links} median_ns={median} builds={builds} tier_counts={counts:?} samples_ns={samples:?}",
            census.len(), capture.graph().clauses().len(), capture.graph().normalizations().len(),
        );
    });
}

#[test]
fn replay_plan_transient_index_visits_links_once_for_growing_bodies() {
    for units in [4, 8, 16, 32] {
        measure_growing_transient(units, 1, true);
    }
}

#[test]
#[ignore]
fn replay_plan_transient_construction_curve() {
    let units = std::env::var("PLAN_CURVE_UNITS").unwrap().parse().unwrap();
    let builds = std::env::var("PLAN_CURVE_BUILDS")
        .ok()
        .map(|value| value.parse().unwrap())
        .unwrap_or(3);
    measure_growing_transient(units, builds, false);
}

fn transient_generated_case(seed: usize, mode: usize, reverse: bool) -> usize {
    use super::super::super::structural_capture::{CapturedLiteral, CapturedTransientLink};
    let (mut session, first, control) = prepared_script(LINKED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (ab bc))");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let root_position = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.source == ClauseSource::OriginalAssertion)
        .unwrap();
    let artifact = capture.graph().clauses()[root_position].artifact;
    let (source, emission, _) = census
        .planning_records()
        .find(|(source, emission, administrative)| {
            !administrative
                && emission.artifact() == artifact
                && matches!(source, CheckedOccurrenceSource::Long { .. })
        })
        .unwrap();
    assert!(!artifact.is_local());
    let template_record = capture
        .graph()
        .links()
        .iter()
        .find(|link| {
            matches!(
                capture.graph().introductions()[link.record],
                IntroductionRecipe::Theory(_)
            )
        })
        .unwrap()
        .record;
    let handle = capture.graph().step_of_record(template_record).unwrap();
    let mut template = capture.graph().introductions()[template_record].clone();
    if let IntroductionRecipe::Theory(theory) = &mut template {
        theory.clause = emission
            .semantic()
            .iter()
            .map(|literal| CapturedLiteral {
                atom: CapturedAtom::SatVariable(literal.var()),
                positive: !literal.is_negated(),
            })
            .collect();
    }
    let (_, _, _, view) = census.planning_context();
    let guard = emission
        .raw()
        .iter()
        .copied()
        .find(|literal| view.is_selector(literal.var()))
        .unwrap();
    assert!(guard.is_negated());
    let scope = capture
        .graph()
        .introductions()
        .iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Scope { .. }))
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(root_position, ArtifactId::LOCAL);
    capture.graph_mut_for_test().clear_normalizations_for_test();
    for link in capture.graph_mut_for_test().links_mut_for_test() {
        link.artifact = ArtifactId::LOCAL;
    }
    let mut records = Vec::new();
    for _ in 0..3 {
        let record = capture.graph().introductions().len();
        capture
            .graph_mut_for_test()
            .insert_introduction_for_test(record, template.clone());
        records.push(record);
    }
    if mode == 11 {
        let IntroductionRecipe::Theory(theory) = &template else {
            unreachable!()
        };
        capture.graph_mut_for_test().introductions_mut_for_test()[records[0]] =
            IntroductionRecipe::TrustedLearned {
                clause: theory.clause.clone(),
                scope: theory.scope,
            };
    }
    let mut order = [0, 1, 2];
    order.rotate_left(seed % 3);
    if reverse {
        order.reverse();
    }
    for (position, &label) in order.iter().enumerate() {
        let mut record = records[label];
        let mut target = emission.raw().to_vec();
        target.rotate_left(seed % emission.raw().len());
        if seed.is_multiple_of(2) {
            target.push(target[0]);
        }
        match mode {
            0 => {}
            1 if label == 1 => {
                let IntroductionRecipe::Theory(theory) = &template else {
                    unreachable!()
                };
                capture.graph_mut_for_test().introductions_mut_for_test()[record] =
                    IntroductionRecipe::TrustedLearned {
                        clause: theory.clause.clone(),
                        scope: theory.scope,
                    };
            }
            2 => {
                let IntroductionRecipe::Theory(theory) = &template else {
                    unreachable!()
                };
                capture.graph_mut_for_test().introductions_mut_for_test()[record] =
                    IntroductionRecipe::TrustedLearned {
                        clause: theory.clause.clone(),
                        scope: theory.scope,
                    };
            }
            3 if label == 1 => {
                let IntroductionRecipe::Theory(theory) =
                    &mut capture.graph_mut_for_test().introductions_mut_for_test()[record]
                else {
                    unreachable!()
                };
                theory.scope = Some(scope);
            }
            4 if label == 1 => {
                target.retain(|literal| *literal != guard);
                record = records[order[0]];
            }
            5 | 6 => {
                if position == if mode == 5 { 0 } else { 2 } {
                    record = usize::MAX;
                } else {
                    let IntroductionRecipe::Theory(theory) = &template else {
                        unreachable!()
                    };
                    capture.graph_mut_for_test().introductions_mut_for_test()[record] =
                        IntroductionRecipe::TrustedLearned {
                            clause: theory.clause.clone(),
                            scope: theory.scope,
                        };
                }
            }
            7 | 8 => {
                if position == if mode == 7 { 0 } else { 2 } {
                    target.push(!guard);
                } else {
                    let IntroductionRecipe::Theory(theory) = &template else {
                        unreachable!()
                    };
                    capture.graph_mut_for_test().introductions_mut_for_test()[record] =
                        IntroductionRecipe::TrustedLearned {
                            clause: theory.clause.clone(),
                            scope: theory.scope,
                        };
                }
            }
            9 if label == 1 => {
                target = vec![Lit(u32::MAX - 2)];
                record = usize::MAX;
            }
            10 if label == 1 => {
                let IntroductionRecipe::Theory(theory) =
                    &mut capture.graph_mut_for_test().introductions_mut_for_test()[record]
                else {
                    unreachable!()
                };
                theory.clause = vec![CapturedLiteral {
                    atom: CapturedAtom::SatVariable(guard.var()),
                    positive: true,
                }]
                .into();
            }
            11 => {
                record = records[0];
            }
            12 if label == 0 => {
                let IntroductionRecipe::Theory(theory) =
                    &mut capture.graph_mut_for_test().introductions_mut_for_test()[record]
                else {
                    unreachable!()
                };
                theory.clause = vec![CapturedLiteral {
                    atom: CapturedAtom::SatVariable(Var(1000)),
                    positive: true,
                }]
                .into();
            }
            13 => {
                target = vec![Lit(u32::MAX - 2)];
            }
            14 if label == 1 => {
                record = usize::MAX;
            }
            15 => {
                if position == 0 {
                    record = usize::MAX;
                }
                if position == 2 {
                    record = scope;
                }
            }
            16..=18 => {
                if position == 2 && mode == 16 {
                    record = usize::MAX;
                } else if position == 0 && mode != 16 {
                    if mode == 17 {
                        target.push(!guard);
                    } else {
                        record = usize::MAX;
                    }
                } else {
                    let IntroductionRecipe::Theory(theory) = &template else {
                        unreachable!()
                    };
                    capture.graph_mut_for_test().introductions_mut_for_test()[record] =
                        IntroductionRecipe::TrustedLearned {
                            clause: theory.clause.clone(),
                            scope: theory.scope,
                        };
                }
            }
            19 => {
                if position == 0 {
                    record = scope;
                }
                if position == 1 {
                    target.push(!guard);
                }
            }
            _ => {}
        }
        capture
            .graph_mut_for_test()
            .push_link_for_test(CapturedTransientLink {
                artifact: if mode == 14 && label == 1 {
                    ArtifactId::LOCAL
                } else {
                    artifact
                },
                handle,
                record,
                target: TransientLinkTarget::Clause(target.into()),
            });
    }
    if matches!(mode, 16..=18) {
        capture
            .graph_mut_for_test()
            .push_link_for_test(CapturedTransientLink {
                artifact,
                handle,
                record: if mode == 16 { records[order[2]] } else { scope },
                target: TransientLinkTarget::Clause(
                    if mode == 17 {
                        vec![!guard]
                    } else {
                        emission.raw().to_vec()
                    }
                    .into(),
                ),
            });
    }
    let bindings = reference_bindings(capture.graph(), &control).unwrap();
    let mut occurrences = 0;
    for (record_source, record_emission, administrative) in census.planning_records() {
        if administrative {
            continue;
        }
        let actual = NeededRecords::resolve_for_test(
            capture.graph(),
            &second,
            &control,
            record_source,
            record_emission,
            view,
        );
        let expected = reference_resolve(
            capture.graph(),
            &control,
            &bindings,
            record_source,
            record_emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(
            actual, expected,
            "seed={seed} mode={mode} reverse={reverse}"
        );
        occurrences += 1;
    }
    let answer =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view);
    let closure = NeededRecords::new(capture.graph(), &second, &control).unwrap();
    for indexed in [false, true] {
        assert_eq!(
            answer,
            closure.tier_path_for_test(emission, view, false, indexed),
            "seed={seed} mode={mode} reverse={reverse} indexed={indexed}"
        );
    }
    match mode {
        0 | 1 => assert_eq!(answer.unwrap().unwrap().0.record, records[0]),
        11 => assert_eq!(answer.unwrap().unwrap().0.record, records[0]),
        5 | 7 | 10 | 15 | 17 | 18 => assert_eq!(
            answer,
            Err(reference_rejected(ReplayIncompatibility::MissingRecipe))
        ),
        6 | 8 => assert_eq!(
            answer,
            Err(reference_rejected(ReplayIncompatibility::InvalidRecipe))
        ),
        9 | 14 => assert!(matches!(
            answer,
            Ok(Some((_, ClauseDiscovery::Transient, _)))
        )),
        12 => assert_eq!(answer.unwrap().unwrap().0.record, records[1]),
        13 => assert_eq!(answer, Ok(None)),
        _ => assert_eq!(
            answer,
            Err(reference_rejected(ReplayIncompatibility::InvalidRecipe)),
            "seed={seed} mode={mode} reverse={reverse}"
        ),
    }
    occurrences
}

#[test]
fn replay_plan_transient_generated_rows_match_the_frozen_reference() {
    let mut cases = 0;
    let mut occurrences = 0;
    for seed in 0..16 {
        for mode in 0..20 {
            for reverse in [false, true] {
                occurrences += transient_generated_case(seed, mode, reverse);
                cases += 1;
            }
        }
    }
    eprintln!("TRANSIENT-ORACLE generated_cases={cases} occurrences={occurrences} disagreements=0");
}

#[test]
fn replay_plan_transient_index_checks_its_view_and_polls_every_link() {
    use super::super::super::replay_plan::build_meter;
    use crate::check_control::StopReason;
    use crate::engine::retained::RetainedAbort;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    with_growing_transient_capture(8, |capture, census, _| {
        let (snapshot, _, _, view) = census.planning_context();
        let ticks = Rc::new(Cell::new(0));
        let threshold = Rc::new(Cell::new(usize::MAX));
        let counter = Rc::clone(&ticks);
        let stop_at = Rc::clone(&threshold);
        let limits = crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..Default::default()
        };
        let control = CheckControl::with_test_clock(&limits, move || {
            let n = counter.get() + 1;
            counter.set(n);
            if n >= stop_at.get() {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        let base = ticks.get();
        build_meter::reset();
        closure.transient_index_for_test(view).unwrap();
        assert_eq!(ticks.get() - base, capture.graph().links().len());
        assert_eq!(build_meter::transient_rows(), capture.graph().links().len());
        let base = ticks.get();
        closure.transient_index_for_test(view).unwrap();
        assert_eq!(ticks.get(), base, "reuse must not visit links again");
        closure.poison_view_for_test();
        assert_eq!(
            closure.transient_index_for_test(view),
            Err(reference_rejected(ReplayIncompatibility::InvalidRecipe)),
        );
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        let base = ticks.get();
        let offset = capture.graph().links().len() / 2;
        threshold.set(base + offset);
        assert_eq!(
            closure.transient_index_for_test(view),
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                StopReason::TimedOut
            ))),
        );
        assert_eq!(ticks.get() - base, offset);
        assert!(!closure.transient_index_is_cached_for_test());
    });
}

fn assert_every_fixture_occurrence_matches_reference(
    capture: &CaptureCarrier,
    census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
    control: &CheckControl,
) -> (usize, [usize; 8]) {
    let (snapshot, _, _, view) = census.planning_context();
    let bindings = reference_bindings(capture.graph(), control).unwrap();
    let records: Vec<_> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .collect();
    let inputs: Vec<_> = records
        .iter()
        .map(|(source, emission, _)| (*source, &***emission))
        .collect();
    let results =
        NeededRecords::resolve_sequence_for_test(capture.graph(), snapshot, control, &inputs, view)
            .unwrap();
    let direct = NeededRecords::resolve_direct_sequence_for_test(
        capture.graph(),
        snapshot,
        control,
        &inputs,
        view,
    )
    .unwrap();
    assert_eq!(results, direct);
    let indexed = NeededRecords::resolve_indexed_sequence_for_test(
        capture.graph(),
        snapshot,
        control,
        &inputs,
        view,
    )
    .unwrap();
    assert_eq!(results, indexed);
    let mut counts = [0; 8];
    for ((source, emission, _), actual) in records.iter().zip(&results) {
        let expected = reference_resolve(
            capture.graph(),
            control,
            &bindings,
            *source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(*actual, expected);
        let index = match actual {
            Ok(Some((_, discovery, _))) => *discovery as usize,
            Ok(None) => 6,
            Err(_) => 7,
        };
        counts[index] += 1;
    }
    (records.len(), counts)
}

fn with_root_bucket_capture(
    rows: usize,
    run: impl FnOnce(
        &mut CaptureCarrier,
        &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
        &CheckControl,
        ClauseOrigin,
    ),
) {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (source, emission, _) = census.planning_records().next().unwrap();
    assert!(matches!(source, CheckedOccurrenceSource::Unit { .. }));
    assert!(!emission.artifact().is_local());
    assert!(!emission.raw().is_empty());
    let (unit_row, _, _, _) = plan_order_root_rows(&mut capture, &census, &control);
    let record = capture.graph().clauses()[unit_row].record;
    let foreign = capture.graph().clauses()[unit_row].artifact;
    assert!(!emission.ancestry_contains(foreign));
    for index in 0..capture.graph().clauses().len() {
        capture
            .graph_mut_for_test()
            .set_clause_artifact_to(index, foreign);
    }
    capture.graph_mut_for_test().clear_normalizations_for_test();
    let origin = ClauseOrigin { record, ordinal: 0 };
    let closure = NeededRecords::new(capture.graph(), &second, &control).unwrap();
    assert_eq!(
        canonical_clause(&closure.body(origin).unwrap()),
        canonical_clause(emission.semantic())
    );
    // Repeated rows and survivor entries exercise the root bucket's
    // multiplicity independently of native SAT occurrence enumeration.
    let start = capture.graph().clauses().len();
    capture
        .graph_mut_for_test()
        .pad_clauses_for_test(start + rows);
    for index in start..start + rows {
        let graph = capture.graph_mut_for_test();
        graph.set_clause_record_to(index, origin.record);
        graph.set_clause_ordinal_to(index, origin.ordinal);
        graph.set_clause_artifact_to(index, ArtifactId::LOCAL);
    }
    capture.reseal_counts_for_test();
    run(&mut capture, &census, &control, origin);
}

#[test]
#[ignore]
fn replay_plan_root_equal_body_bucket_curve() {
    use super::super::super::replay_plan::build_meter;
    let units: usize = std::env::var("PLAN_CURVE_UNITS").unwrap().parse().unwrap();
    with_root_bucket_capture(units, |capture, census, control, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (source, emission, _) = census.planning_records().next().unwrap();
        let inputs = vec![(source, &**emission); units];
        build_meter::reset();
        let start = std::time::Instant::now();
        let plan = ReplayPlan::from_survivors(
            capture.graph(),
            snapshot,
            control,
            view,
            inputs
                .iter()
                .map(|(source, emission)| (*source, *emission, false)),
            |artifact| census.planning_context().2.contains(artifact),
        )
        .unwrap();
        let nanos = start.elapsed().as_nanos();
        assert!(plan
            .occurrences
            .iter()
            .all(|answer| *answer == Some(origin)));
        assert!(plan
            .discoveries
            .iter()
            .all(|discovery| *discovery == ClauseDiscovery::RootConsequence));
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let base_rows = capture
            .graph()
            .clauses()
            .iter()
            .filter(|clause| {
                canonical_clause(
                    &reference_body(
                        capture.graph(),
                        &bindings,
                        &mut ReferenceCounters::default(),
                        ClauseOrigin {
                            record: clause.record,
                            ordinal: clause.ordinal,
                        },
                    )
                    .unwrap(),
                ) == canonical_clause(emission.semantic())
            })
            .count();
        let rows = build_meter::root_rows();
        if std::env::var("PLAN_CURVE_BASELINE").as_deref() != Ok("1") {
            assert_eq!(
                rows,
                capture.graph().clauses().len() + capture.graph().links().len()
            );
        } else {
            assert_eq!(rows, units * base_rows);
        }
        eprintln!("ROOT-BUCKET occurrences={units} distinct_bodies=1 clauses={} events={} links=0 root_rows={rows} rows_per_occ={} plan_ns={nanos}", capture.graph().clauses().len(), capture.graph().normalizations().len(), rows as f64 / units as f64);
    });
}

#[test]
fn replay_plan_transient_lookup_observes_a_stop_after_cached_tiers() {
    use crate::check_control::StopReason;
    use crate::engine::retained::RetainedAbort;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    with_growing_transient_capture(4, |capture, census, _| {
        let (snapshot, _, _, view) = census.planning_context();
        let (source, emission, _) = census
            .planning_records()
            .find(|(source, emission, administrative)| {
                !administrative
                    && emission.artifact().is_local()
                    && matches!(source, CheckedOccurrenceSource::Long { .. })
            })
            .unwrap();
        let ticks = Rc::new(Cell::new(0));
        let threshold = Rc::new(Cell::new(usize::MAX));
        let counter = Rc::clone(&ticks);
        let stop_at = Rc::clone(&threshold);
        let limits = crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..Default::default()
        };
        let control = CheckControl::with_test_clock(&limits, move || {
            let n = counter.get() + 1;
            counter.set(n);
            if n >= stop_at.get() {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.transient_index_for_test(view).unwrap();
        assert!(matches!(
            closure.resolve_cached_for_test(source, emission, view),
            Ok(Some((_, ClauseDiscovery::Transient, _)))
        ));
        let base = ticks.get();
        assert!(matches!(
            closure.resolve_cached_for_test(source, emission, view),
            Ok(Some((_, ClauseDiscovery::Transient, _)))
        ));
        assert_eq!(ticks.get() - base, 3);
        threshold.set(ticks.get() + 3);
        assert_eq!(
            closure.resolve_cached_for_test(source, emission, view),
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                StopReason::TimedOut
            ))),
        );
    });
}

#[test]
fn replay_plan_root_index_visits_rows_once_for_bucket_multiplicity() {
    use super::super::super::replay_plan::build_meter;
    for rows in [8, 16, 32, 64] {
        with_root_bucket_capture(rows, |capture, census, control, origin| {
            let (snapshot, _, _, view) = census.planning_context();
            let (source, emission, _) = census.planning_records().next().unwrap();
            let inputs = vec![(source, &**emission); rows];
            build_meter::reset();
            let answers = NeededRecords::resolve_indexed_sequence_for_test(
                capture.graph(),
                snapshot,
                control,
                &inputs,
                view,
            )
            .unwrap();
            assert!(answers.iter().all(|answer| *answer
                == Ok(Some((
                    origin,
                    ClauseDiscovery::RootConsequence,
                    vec![ArtifactId::LOCAL]
                )))));
            assert_eq!(
                build_meter::root_rows(),
                capture.graph().clauses().len() + capture.graph().links().len()
            );
        });
    }
}

fn root_index_generated_case(rows: usize, seed: usize, mode: usize, reverse: bool) -> usize {
    use super::super::super::structural_capture::CapturedTransientLink;
    let mut compared = 0;
    with_root_bucket_capture(rows, |capture, census, control, origin| {
        let (_, emission, _) = census.planning_records().next().unwrap();
        let foreign = capture.graph().clauses()[0].artifact;
        let start = capture.graph().clauses().len() - rows;
        let mut other = capture.graph().introductions()[origin.record].clone();
        let root = capture
            .graph()
            .introductions()
            .iter()
            .find(|recipe| matches!(recipe, IntroductionRecipe::Root { .. }))
            .unwrap()
            .clone();
        if mode >= 10 {
            other = root;
            let IntroductionRecipe::Root { clauses, .. } = &mut other else {
                unreachable!()
            };
            let mut body = emission.semantic().to_vec();
            if matches!(mode, 16 | 17 | 27) {
                let selector = census
                    .planning_context()
                    .3
                    .selector_variables()
                    .next()
                    .unwrap();
                body.push(if mode == 16 || mode == 27 {
                    selector.neg()
                } else {
                    selector.pos()
                });
            }
            *clauses = if matches!(mode, 21 | 22 | 25 | 26) {
                Vec::new().into_boxed_slice()
            } else {
                vec![body.clone().into_boxed_slice(), body.into_boxed_slice()].into_boxed_slice()
            };
        }
        let other_record = capture.graph().introductions().len();
        capture
            .graph_mut_for_test()
            .insert_introduction_for_test(other_record, other);
        let handle = capture.graph().step_of_record(origin.record).unwrap();
        for offset in 0..rows {
            let position = start + offset;
            let graph = capture.graph_mut_for_test();
            match mode {
                1 if (offset + seed).is_multiple_of(2) => {
                    graph.set_clause_artifact_to(position, foreign)
                }
                2 => graph.set_clause_artifact_to(position, foreign),
                3..=5 | 8 | 18 if !offset.is_multiple_of(2) => {
                    graph.set_clause_record_to(position, other_record)
                }
                10..=12 | 16..=17 | 27 => {
                    graph.set_clause_record_to(position, other_record);
                    graph.set_clause_ordinal_to(position, (offset % 2) as u32);
                    if mode == 12 || mode == 27 {
                        graph.set_clause_artifact_to(position, emission.artifact());
                    }
                }
                _ => {}
            }
        }
        if matches!(mode, 4..=7 | 19) {
            let damaged = if matches!(mode, 4 | 6 | 19) {
                start
            } else {
                start + rows - 1
            };
            if matches!(mode, 6 | 7) {
                capture
                    .graph_mut_for_test()
                    .set_clause_artifact_to(damaged, foreign);
            }
            plan_order_damage_clause_body(capture, damaged);
        }
        if matches!(mode, 23..=26) {
            let graph = capture.graph_mut_for_test();
            if mode == 23 || mode >= 25 {
                graph.set_clause_record_to(start, usize::MAX);
                if rows > 1 && mode == 23 {
                    graph.set_clause_ordinal_to(start + rows - 1, u32::MAX);
                }
            } else {
                graph.set_clause_ordinal_to(start, u32::MAX);
                if rows > 1 {
                    graph.set_clause_record_to(start + rows - 1, usize::MAX);
                }
            }
        }
        if matches!(mode, 8 | 9 | 13..=15 | 18..=22 | 25 | 26) {
            for offset in 0..rows {
                let record = if (mode == 15 && offset == 0)
                    || (mode == 18 && offset + 1 == rows)
                    || (mode == 21 && offset.is_multiple_of(2))
                    || (mode == 22 && !offset.is_multiple_of(2))
                {
                    usize::MAX
                } else if (mode == 14 && offset > 0) || matches!(mode, 21 | 22 | 25 | 26) {
                    other_record
                } else {
                    origin.record
                };
                let artifact = if mode == 9 || mode == 20 {
                    ArtifactId::LOCAL
                } else {
                    emission.artifact()
                };
                capture
                    .graph_mut_for_test()
                    .push_link_for_test(CapturedTransientLink {
                        artifact,
                        handle,
                        record,
                        target: TransientLinkTarget::Clause(
                            vec![Var(1000).pos()].into_boxed_slice(),
                        ),
                    });
            }
            if matches!(mode, 13..=15 | 20..=22) {
                for position in start..start + rows {
                    capture
                        .graph_mut_for_test()
                        .set_clause_artifact_to(position, foreign);
                }
            }
        }
        if matches!(mode, 28 | 29) {
            let bindings = reference_bindings(capture.graph(), control).unwrap();
            let (_, _, _, view) = census.planning_context();
            let same = |origin| {
                reference_same_body(
                    &reference_body(
                        capture.graph(),
                        &bindings,
                        &mut ReferenceCounters::default(),
                        origin,
                    )
                    .unwrap(),
                    emission.semantic(),
                    view,
                    &mut ReferenceCounters::default(),
                )
                .unwrap()
            };
            let donor = capture
                .graph()
                .clauses()
                .iter()
                .map(|row| ClauseOrigin {
                    record: row.record,
                    ordinal: row.ordinal,
                })
                .find(|origin| !same(*origin))
                .unwrap();
            let matching: Vec<_> = capture
                .graph()
                .clauses()
                .iter()
                .enumerate()
                .filter_map(|(position, row)| {
                    same(ClauseOrigin {
                        record: row.record,
                        ordinal: row.ordinal,
                    })
                    .then_some(position)
                })
                .collect();
            for position in matching {
                let graph = capture.graph_mut_for_test();
                graph.set_clause_record_to(position, donor.record);
                graph.set_clause_ordinal_to(position, donor.ordinal);
                graph.set_clause_artifact_to(position, foreign);
            }
            for _ in 0..rows {
                capture
                    .graph_mut_for_test()
                    .push_link_for_test(CapturedTransientLink {
                        artifact: emission.artifact(),
                        handle,
                        record: if mode == 29 {
                            usize::MAX
                        } else {
                            origin.record
                        },
                        target: TransientLinkTarget::Clause(
                            vec![Var(1000).pos()].into_boxed_slice(),
                        ),
                    });
            }
        }
        if reverse {
            capture
                .graph_mut_for_test()
                .clauses_mut_for_test()
                .reverse();
            capture.graph_mut_for_test().links_mut_for_test().reverse();
        }
        capture.reseal_counts_for_test();
        let (count, _) =
            assert_every_fixture_occurrence_matches_reference(capture, census, control);
        compared += count;
        let (source, emission, _) = census.planning_records().next().unwrap();
        let (snapshot, _, _, view) = census.planning_context();
        let inputs = [(source, &**emission); 3];
        let answers = NeededRecords::resolve_indexed_sequence_for_test(
            capture.graph(),
            snapshot,
            control,
            &inputs,
            view,
        )
        .unwrap();
        let expected = reference_resolve(
            capture.graph(),
            control,
            &reference_bindings(capture.graph(), control).unwrap(),
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert!(answers.iter().all(|answer| *answer == expected));
        if mode == 28 {
            assert!(matches!(
                expected,
                Ok(Some((_, ClauseDiscovery::RootConsequence, _)))
            ));
        } else if mode == 29 {
            assert_eq!(
                expected,
                Err(reference_rejected(ReplayIncompatibility::MissingRecipe))
            );
        } else if mode == 27 {
            // The exact tier accepts duplicated Root clauses. Root discovery
            // still compares complete origins after ancestry membership.
            let needed = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
            needed.root_index_for_test(view).unwrap();
            let root_answer = needed.root_lookup_for_test(emission, view);
            if rows == 1 {
                assert_eq!(
                    root_answer,
                    Ok(Some((
                        ClauseOrigin {
                            record: other_record,
                            ordinal: 0
                        },
                        ClauseDiscovery::RootConsequence,
                        vec![emission.artifact()],
                    )))
                );
            } else {
                assert_eq!(
                    root_answer,
                    Err(reference_rejected(ReplayIncompatibility::InvalidRecipe))
                );
            }
        }
        compared += inputs.len();
    });
    compared
}

#[test]
fn replay_plan_root_index_generated_buckets_match_every_reference_occurrence() {
    let mut cases = 0;
    let mut occurrences = 0;
    for rows in [1, 2, 7, 31] {
        for seed in 0..4 {
            for mode in 0..30 {
                for reverse in [false, true] {
                    occurrences += root_index_generated_case(rows, seed, mode, reverse);
                    cases += 1;
                }
            }
        }
    }
    eprintln!("ROOT-GENERATED cases={cases} occurrences={occurrences} disagreements=0");
}

#[test]
fn replay_plan_duplicate_root_native_capture_matches_every_reference_occurrence() {
    let (mut session, first, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(push 1)(assert (and (or p q) (or q p)))(check-sat)",
    );
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (count, counts) =
        assert_every_fixture_occurrence_matches_reference(&capture, &census, &control);
    assert!(counts[ClauseDiscovery::Exact as usize] > 0);
    eprintln!("PLAN-ALL-ORACLE duplicate-root-native: occurrences={count} counts={counts:?} disagreements=0");
}

#[test]
fn replay_plan_root_index_reuses_summaries_checks_view_and_observes_stops() {
    use crate::check_control::StopReason;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    with_root_bucket_capture(16, |capture, census, _, _| {
        let (snapshot, _, _, view) = census.planning_context();
        let (source, emission, _) = census.planning_records().next().unwrap();
        let ticks = Rc::new(Cell::new(0));
        let threshold = Rc::new(Cell::new(usize::MAX));
        let limits = crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..Default::default()
        };
        let make_control = || {
            let counter = Rc::clone(&ticks);
            let stop_at = Rc::clone(&threshold);
            CheckControl::with_test_clock(&limits, move || {
                let next = counter.get() + 1;
                counter.set(next);
                if next >= stop_at.get() {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            })
        };
        let control = make_control();
        let stopped =
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut));
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        let before = ticks.get();
        threshold.set(before + 2);
        assert_eq!(closure.root_index_for_test(view), Err(stopped));
        assert_eq!(ticks.get() - before, 2);
        assert!(!closure.root_index_is_cached_for_test());

        threshold.set(usize::MAX);
        let control = make_control();
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.root_index_for_test(view).unwrap();
        assert!(closure.root_index_is_cached_for_test());
        assert!(!closure.root_membership_is_cached_for_test(emission.artifact()));
        let before = ticks.get();
        threshold.set(before + 3);
        assert_eq!(
            closure.resolve_cached_for_test(source, emission, view),
            Err(stopped)
        );
        assert_eq!(ticks.get() - before, 3);
        assert!(!closure.root_membership_is_cached_for_test(emission.artifact()));

        threshold.set(usize::MAX);
        let control = make_control();
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.root_index_for_test(view).unwrap();
        let expected = closure
            .resolve_cached_for_test(source, emission, view)
            .unwrap();
        assert!(matches!(
            expected,
            Some((_, ClauseDiscovery::RootConsequence, _))
        ));
        assert!(closure.root_membership_is_cached_for_test(emission.artifact()));
        let before = ticks.get();
        assert_eq!(
            closure
                .resolve_cached_for_test(source, emission, view)
                .unwrap(),
            expected
        );
        assert_eq!(ticks.get() - before, 2);
        threshold.set(ticks.get() + 2);
        assert_eq!(
            closure.resolve_cached_for_test(source, emission, view),
            Err(stopped)
        );
        threshold.set(usize::MAX);
        closure.poison_view_for_test();
        assert_eq!(
            closure.root_index_for_test(view),
            Err(reference_rejected(ReplayIncompatibility::InvalidRecipe))
        );
    });
}

#[test]
fn replay_plan_root_index_summaries_preserve_scan_order_under_partitioning() {
    let mut cases = 0;
    for count in [1, 2, 7, 31] {
        for seed in 0..64 {
            for reverse in [false, true] {
                let mut rows: Vec<_> = (0..count)
                    .map(|position| {
                        (
                            position,
                            ClauseOrigin {
                                record: (position + seed) % 3,
                                ordinal: ((position + seed) % 2) as u32,
                            },
                            ArtifactId::LOCAL,
                        )
                    })
                    .collect();
                rows.rotate_left(seed % count);
                if reverse {
                    rows.reverse();
                }
                let groups: Vec<_> = rows.iter().map(|row| (row.0 + seed) % 5).collect();
                let first = rows.iter().min_by_key(|row| row.0).copied();
                let ambiguity = first.and_then(|first| {
                    rows.iter()
                        .filter(|row| row.1 != first.1)
                        .min_by_key(|row| row.0)
                        .map(|row| row.0)
                });
                assert_eq!(
                    NeededRecords::root_summary_for_test(&rows, &groups),
                    (first, ambiguity)
                );
                cases += 1;
            }
        }
    }
    eprintln!("ROOT-SUMMARY cases={cases} disagreements=0");
}

#[test]
fn replay_plan_root_index_membership_and_summary_work_uses_the_smaller_partition() {
    use super::super::super::structural_capture::CapturedTransientLink;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    for add_owned_link in [false, true] {
        with_root_bucket_capture(16, |capture, census, _, origin| {
            let (snapshot, _, _, view) = census.planning_context();
            let (_, emission, _) = census.planning_records().next().unwrap();
            if add_owned_link {
                let handle = capture.graph().step_of_record(origin.record).unwrap();
                capture
                    .graph_mut_for_test()
                    .push_link_for_test(CapturedTransientLink {
                        artifact: emission.artifact(),
                        handle,
                        record: origin.record,
                        target: TransientLinkTarget::Clause(
                            vec![Var(1000).pos()].into_boxed_slice(),
                        ),
                    });
            }
            let ticks = Rc::new(Cell::new(0));
            let counter = Rc::clone(&ticks);
            let control = CheckControl::with_test_clock(
                &crate::query::CheckLimits {
                    timeout: Some(Duration::from_millis(500)),
                    ..Default::default()
                },
                move || {
                    counter.set(counter.get() + 1);
                    Duration::ZERO
                },
            );
            let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
            closure.root_index_for_test(view).unwrap();
            let ids = emission.ancestry_ids().count();
            assert_eq!(ids, 1);
            let before = ticks.get();
            let result = closure.root_lookup_for_test(emission, view).unwrap();
            assert!(matches!(
                result,
                Some((_, ClauseDiscovery::RootConsequence, _))
            ));
            assert_eq!(ticks.get() - before, 1 + 2 * ids + 1);
            let before = ticks.get();
            assert_eq!(
                closure.root_lookup_for_test(emission, view).unwrap(),
                result
            );
            assert_eq!(ticks.get() - before, 1);
        });
    }
}

#[test]
fn replay_plan_root_index_body_cache_keeps_distinct_inspected_bodies() {
    with_root_bucket_capture(4, |capture, census, control, _| {
        let (snapshot, _, _, view) = census.planning_context();
        let records: Vec<_> = census.planning_records().collect();
        let pair = records
            .iter()
            .enumerate()
            .find_map(|(i, (_, left, _))| {
                records[i + 1..].iter().find_map(|(_, right, _)| {
                    (left.artifact() == right.artifact()
                        && canonical_clause(left.semantic()) != canonical_clause(right.semantic()))
                    .then_some((&***left, &***right))
                })
            })
            .expect("two inspected bodies sharing an artifact");
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let origin = capture
            .graph()
            .clauses()
            .iter()
            .find_map(|row| {
                let origin = ClauseOrigin {
                    record: row.record,
                    ordinal: row.ordinal,
                };
                let body = reference_body(
                    capture.graph(),
                    &bindings,
                    &mut ReferenceCounters::default(),
                    origin,
                )
                .ok()?;
                reference_same_body(
                    &body,
                    pair.0.semantic(),
                    view,
                    &mut ReferenceCounters::default(),
                )
                .ok()
                .filter(|same| *same)
                .map(|_| origin)
            })
            .expect("the first body has a captured source");
        let position = capture.graph().clauses().len();
        let graph = capture.graph_mut_for_test();
        graph.pad_clauses_for_test(position + 1);
        graph.set_clause_record_to(position, origin.record);
        graph.set_clause_ordinal_to(position, origin.ordinal);
        graph.set_clause_artifact_to(position, ArtifactId::LOCAL);
        capture.reseal_counts_for_test();
        let expected: Vec<_> = [pair.0, pair.1]
            .into_iter()
            .map(|emission| {
                NeededRecords::new(capture.graph(), snapshot, control)
                    .unwrap()
                    .root_lookup_for_test(emission, view)
                    .unwrap()
            })
            .collect();
        assert_ne!(expected[0], expected[1]);
        let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        for _ in 0..3 {
            for (emission, expected) in [pair.0, pair.1].into_iter().zip(&expected) {
                assert_eq!(
                    closure.root_lookup_for_test(emission, view).unwrap(),
                    *expected
                );
            }
        }
    });
}
#[test]
fn replay_plan_native_own_artifact_link_refuses_after_mismatched_source_row() {
    use super::super::super::replay_plan::{ClauseDiscovery, NeededRecords};
    use super::super::super::structural_capture::TransientLinkTarget;
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let script = concat!(
        "(set-logic QF_UF)",
        "(declare-const p Bool)(declare-const q Bool)(declare-const s Bool)",
        "(declare-const t Bool)(declare-const u Bool)",
        "(define-fun h () Bool (or (and p q) (and p (not q)) (not p)))",
        "(assert (= h u))(assert (= (or h s) t))(check-sat)",
    );
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let h = dag
        .args(dag.assertions[0])
        .iter()
        .copied()
        .find(|&id| dag.node(id).operator == Operator::Or)
        .expect("the shared tautology has a gate");
    let owner = {
        let mut encoder = capture_encoder(&first, &control, &dag);
        encoder.bind_certificate_nodes();
        let activation = encoder.solver.certificate.activation_prefix();
        let h_lit = encoder.lit(h);
        let learned = encoder.solver.learn_decision_for_test(&activation, !h_lit);
        assert!(!learned.is_local());
        assert!(matches!(
            encoder.solver.solve(&activation, &mut || false),
            SolveResult::Sat
        ));
        let true_lit = encoder.true_lit;
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, _, _, view) = census.planning_context();
    let project = |raw: &[Lit]| {
        let mut body: Vec<_> = raw
            .iter()
            .copied()
            .filter(|lit| !view.is_selector(lit.var()))
            .collect();
        body.sort_unstable();
        body.dedup();
        body
    };
    let (source, emission, _) = census
        .planning_records()
        .find(|(source, emission, administrative)| {
            !administrative
                && matches!(source, CheckedOccurrenceSource::Reason { .. })
                && project(emission.raw()).len() == 2
                && !emission.artifact().is_local()
        })
        .expect("the learner propagates Q through the native binary source");
    let (intact_count, _) =
        assert_every_fixture_occurrence_matches_reference(&capture, &census, &control);
    let before =
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view)
            .unwrap()
            .expect("the intact native source resolves");
    assert_eq!(before.1, ClauseDiscovery::Exact);
    let link_position = capture
        .graph()
        .links()
        .iter()
        .position(|link| {
            let target = match &link.target {
                TransientLinkTarget::Clause(raw) => raw.as_ref(),
                TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
            };
            link.artifact == emission.artifact() && project(target) != project(emission.raw())
        })
        .expect("the intact capture owns the unrelated learned H link");
    let native_link = &capture.graph().links()[link_position];
    let native_artifact = native_link.artifact;
    let native_handle = native_link.handle;
    let native_record = native_link.record;
    let TransientLinkTarget::Clause(native_target) = &native_link.target else {
        panic!("the learned H store is a Clause link");
    };
    let native_target = native_target.clone();
    assert_eq!(native_artifact, emission.artifact());
    assert!(emission.ancestry_contains(native_artifact));
    assert!(matches!(
        &capture.graph().introductions()[native_record],
        IntroductionRecipe::TrustedLearned { .. }
    ));
    let bindings = reference_bindings(capture.graph(), &control).unwrap();
    assert_eq!(
        reference_resolve(
            capture.graph(),
            &control,
            &bindings,
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        ),
        Ok(Some(before.clone())),
    );

    let positions: Vec<_> = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .filter(|(_, row)| (row.record, row.ordinal) == (before.0.record, before.0.ordinal))
        .map(|(position, _)| position)
        .collect();
    assert!(!positions.is_empty());
    for position in positions {
        let graph = capture.graph_mut_for_test();
        graph.set_clause_record_to(position, native_record);
        graph.set_clause_ordinal_to(position, 0);
    }
    capture.reseal_counts_for_test();
    let bindings = reference_bindings(capture.graph(), &control).unwrap();
    let missing = reference_resolve(
        capture.graph(),
        &control,
        &bindings,
        source,
        emission,
        view,
        &mut ReferenceCounters::default(),
    );
    assert_eq!(missing, Ok(None));
    assert_eq!(
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view,),
        missing
    );
    let (mismatched_count, _) =
        assert_every_fixture_occurrence_matches_reference(&capture, &census, &control);
    let unchanged = &capture.graph().links()[link_position];
    assert_eq!(unchanged.artifact, native_artifact);
    assert_eq!(unchanged.record, native_record);
    assert_eq!(unchanged.handle, native_handle);
    assert_eq!(
        unchanged.target,
        TransientLinkTarget::Clause(native_target.clone())
    );

    capture.graph_mut_for_test().links_mut_for_test()[link_position].record = usize::MAX;
    capture.reseal_counts_for_test();
    let bindings = reference_bindings(capture.graph(), &control).unwrap();
    let expected = Err(reference_rejected(ReplayIncompatibility::MissingRecipe));
    assert_eq!(
        reference_resolve(
            capture.graph(),
            &control,
            &bindings,
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        ),
        expected,
    );
    assert_eq!(
        NeededRecords::resolve_for_test(capture.graph(), &second, &control, source, emission, view,),
        expected
    );
    let (malformed_count, _) =
        assert_every_fixture_occurrence_matches_reference(&capture, &census, &control);
    eprintln!(
        "PLAN-ALL-ORACLE own-root-native: captures=3 occurrences={} disagreements=0",
        intact_count + mismatched_count + malformed_count
    );
    let altered = &capture.graph().links()[link_position];
    assert_eq!(altered.artifact, native_artifact);
    assert_eq!(altered.target, TransientLinkTarget::Clause(native_target));
    assert_eq!(altered.handle, native_handle);
    eprintln!("OWN-ROOT native_reason={source:?} artifact={:?} mismatched_origin={:?} link={link_position} intact=Exact mismatched_source=None malformed_owned_link=MissingRecipe",
        emission.artifact(), before.0);
}

#[test]
#[ignore]
fn replay_plan_exact_index_rows_curve() {
    use super::super::super::replay_plan::build_meter;
    let units: usize = std::env::var("PLAN_INDEX_UNITS").unwrap().parse().unwrap();
    let (mut session, first, control) = prepared_script(&plan_index_units_script(units));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    build_meter::reset();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.discoveries.iter().all(|tier| matches!(
        tier,
        ClauseDiscovery::Exact | ClauseDiscovery::Administrative
    )));
    let rows = build_meter::elements();
    assert!(rows <= capture.graph().clauses().len() as u64);
    eprintln!("EXACT-ROWS units={units} occurrences={} clauses={} events={} links={} rows={rows} rows_per_occ={:.6}",
        plan.occurrences.len(), capture.graph().clauses().len(), capture.graph().normalizations().len(),
        capture.graph().links().len(), rows as f64 / plan.occurrences.len() as f64);
}

#[test]
fn replay_plan_root_summary_exhaustive_observation_orders() {
    fn direct(
        rows: &[(usize, ClauseOrigin, ArtifactId)],
    ) -> (Option<(usize, ClauseOrigin, ArtifactId)>, Option<usize>) {
        let first = rows.iter().min_by_key(|row| row.0).copied();
        (
            first,
            first.and_then(|first| {
                rows.iter()
                    .filter(|row| row.1 != first.1)
                    .min_by_key(|row| row.0)
                    .map(|row| row.0)
            }),
        )
    }

    fn permutations(items: &[usize]) -> Vec<Vec<usize>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut out = Vec::new();
        for (i, item) in items.iter().enumerate() {
            let mut rest = items.to_vec();
            rest.remove(i);
            for perm in permutations(&rest) {
                let mut full = vec![*item];
                full.extend(perm);
                out.push(full);
            }
        }
        out
    }

    fn partitions(count: usize) -> Vec<Vec<Vec<usize>>> {
        let mut out = Vec::new();
        if count == 0 {
            out.push(Vec::new());
            return out;
        }
        fn rec(
            next: usize,
            count: usize,
            blocks: &mut Vec<Vec<usize>>,
            out: &mut Vec<Vec<Vec<usize>>>,
        ) {
            if next == count {
                out.push(blocks.clone());
                return;
            }
            for block in 0..blocks.len() + 1 {
                if block == blocks.len() && blocks.len() >= 3 {
                    continue;
                }
                if block == blocks.len() {
                    blocks.push(Vec::new());
                }
                blocks[block].push(next);
                rec(next + 1, count, blocks, out);
                blocks[block].pop();
                if block == blocks.len() {
                    blocks.pop();
                }
            }
        }
        rec(0, count, &mut Vec::new(), &mut out);
        out
    }

    let mut cases = 0usize;
    let mut subsets: Vec<Vec<usize>> = vec![Vec::new()];
    for position in 0..5usize {
        let mut grown: Vec<Vec<usize>> = Vec::new();
        for sub in &subsets {
            grown.push(sub.clone());
            let mut with = sub.clone();
            with.push(position);
            grown.push(with);
        }
        subsets = grown;
    }
    for positions in subsets.iter() {
        let count = positions.len();
        for slots in 0..3usize.pow(count as u32) {
            let mut slot = vec![0usize; count];
            let mut value = slots;
            for s in &mut slot {
                *s = value % 3;
                value /= 3;
            }
            for blocks in partitions(count).iter() {
                let perms: Vec<Vec<Vec<usize>>> =
                    blocks.iter().map(|block| permutations(block)).collect();
                let counts: Vec<usize> = perms.iter().map(|p| p.len()).collect();
                let mut index = vec![0usize; blocks.len()];
                loop {
                    let mut rows: Vec<(usize, ClauseOrigin, ArtifactId)> =
                        Vec::with_capacity(count);
                    let mut groups: Vec<usize> = Vec::with_capacity(count);
                    for (b, _block) in blocks.iter().enumerate() {
                        for &row_index in &perms[b][index[b]] {
                            let origin = ClauseOrigin {
                                record: 7 + slot[row_index],
                                ordinal: slot[row_index] as u32,
                            };
                            rows.push((positions[row_index], origin, ArtifactId::LOCAL));
                            groups.push(b);
                        }
                    }
                    assert_eq!(
                        NeededRecords::root_summary_for_test(&rows, &groups),
                        direct(&rows),
                        "rows={rows:?} groups={groups:?}"
                    );
                    cases += 1;
                    let mut carry = true;
                    for i in (0..counts.len()).rev() {
                        if carry {
                            index[i] += 1;
                            if index[i] == counts[i] {
                                index[i] = 0;
                            } else {
                                carry = false;
                            }
                        }
                    }
                    if carry {
                        break;
                    }
                }
            }
        }
    }
    eprintln!("ROOT-SUMMARY-EXHAUSTIVE cases={cases} disagreements=0");
}

#[test]
fn replay_plan_delays_indexes_until_the_fourth_lookup() {
    let mut cases = 0;
    for root in [false, true] {
        for rows in [1, 2, 8, 32] {
            let mut check = |capture: &mut CaptureCarrier,
                             census: &CheckedOccurrenceSnapshot<
                '_,
                RetainedCheckingCertificate<'_>,
            >,
                             control: &CheckControl| {
                let (snapshot, _, _, view) = census.planning_context();
                let (source, emission, _) = census
                    .planning_records()
                    .find(|(source, emission, admin)| {
                        !admin
                            && if root {
                                matches!(source, CheckedOccurrenceSource::Unit { .. })
                            } else {
                                matches!(source, CheckedOccurrenceSource::Long { .. })
                                    && emission.artifact().is_local()
                            }
                    })
                    .unwrap();
                let bindings = reference_bindings(capture.graph(), control).unwrap();
                let reference = reference_resolve(
                    capture.graph(),
                    control,
                    &bindings,
                    source,
                    emission,
                    view,
                    &mut ReferenceCounters::default(),
                );
                for lookups in [3, 4, 5] {
                    super::super::super::replay_plan::build_meter::reset();
                    let adaptive = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
                    let direct = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
                    let indexed = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
                    assert!(!adaptive.root_index_is_cached_for_test());
                    assert!(!adaptive.transient_index_is_cached_for_test());
                    for number in 1..=lookups {
                        let expected = direct.tier_path_for_test(emission, view, root, false);
                        assert_eq!(expected, reference);
                        assert_eq!(
                            indexed.tier_path_for_test(emission, view, root, true),
                            expected
                        );
                        let actual = adaptive.adaptive_tier_for_test(emission, view, root);
                        assert_eq!(actual, expected);
                        assert_eq!(
                            if root {
                                adaptive.root_index_is_cached_for_test()
                            } else {
                                adaptive.transient_index_is_cached_for_test()
                            },
                            number >= 4
                        );
                        let indexed_rows = if root {
                            super::super::super::replay_plan::build_meter::root_rows()
                        } else {
                            super::super::super::replay_plan::build_meter::transient_rows()
                        };
                        let rows = if root {
                            capture.graph().clauses().len() + capture.graph().links().len()
                        } else {
                            capture.graph().links().len()
                        };
                        assert_eq!(indexed_rows, rows * (1 + usize::from(number >= 4)));
                        cases += 1;
                    }
                }
            };
            if root {
                with_root_bucket_capture(rows, |a, b, c, _| check(a, b, c));
            } else {
                with_growing_transient_capture(rows, check);
            }
        }
    }
    eprintln!("INDEX-BOUNDARY comparisons={cases} disagreements=0");
}

#[test]
fn replay_plan_direct_scans_poll_each_row_and_validate_the_view() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    for root in [false, true] {
        let check = |capture: &mut CaptureCarrier,
                     census: &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
                     _: &CheckControl| {
            let (snapshot, _, _, view) = census.planning_context();
            let (_, emission, _) = census
                .planning_records()
                .find(|(source, emission, admin)| {
                    !admin
                        && if root {
                            matches!(source, CheckedOccurrenceSource::Unit { .. })
                        } else {
                            matches!(source, CheckedOccurrenceSource::Long { .. })
                                && emission.artifact().is_local()
                        }
                })
                .unwrap();
            let ticks = Rc::new(Cell::new(0usize));
            let limit = Rc::new(Cell::new(usize::MAX));
            let clock_ticks = Rc::clone(&ticks);
            let clock_limit = Rc::clone(&limit);
            let control = CheckControl::with_test_clock(
                &crate::query::CheckLimits {
                    timeout: Some(Duration::from_millis(500)),
                    ..Default::default()
                },
                move || {
                    clock_ticks.set(clock_ticks.get() + 1);
                    if clock_ticks.get() >= clock_limit.get() {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                },
            );
            let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
            let expected = closure
                .tier_path_for_test(emission, view, root, false)
                .unwrap();
            let before = ticks.get();
            assert_eq!(
                closure.tier_path_for_test(emission, view, root, false),
                Ok(expected.clone())
            );
            let polls = if root {
                emission.ancestry_ids().count()
                    + capture.graph().clauses().len()
                    + capture.graph().links().len()
                    + 1
            } else {
                capture
                    .graph()
                    .links()
                    .iter()
                    .filter(|link| link.artifact == emission.artifact())
                    .count()
            };
            assert_eq!(ticks.get() - before, polls);
            limit.set(ticks.get() + polls);
            assert_eq!(
                closure.tier_path_for_test(emission, view, root, false),
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::TimedOut
                )))
            );
            closure.poison_view_for_test();
            assert_eq!(
                closure.tier_path_for_test(emission, view, root, false),
                Err(reference_rejected(ReplayIncompatibility::InvalidRecipe))
            );
            assert!(!closure.root_index_is_cached_for_test());
            assert!(!closure.transient_index_is_cached_for_test());
        };
        if root {
            with_root_bucket_capture(8, |a, b, c, _| check(a, b, c));
        } else {
            with_growing_transient_capture(8, check);
        }
    }
}

#[test]
#[ignore]
fn replay_plan_index_crossover_curve() {
    use std::time::Instant;
    for root in [false, true] {
        for units in [1, 2, 8, 32, 128] {
            let measure = |capture: &mut CaptureCarrier,
                           census: &CheckedOccurrenceSnapshot<
                '_,
                RetainedCheckingCertificate<'_>,
            >,
                           control: &CheckControl| {
                let (snapshot, _, _, view) = census.planning_context();
                let (_, emission, _) = census
                    .planning_records()
                    .find(|(source, emission, admin)| {
                        !admin
                            && if root {
                                matches!(source, CheckedOccurrenceSource::Unit { .. })
                            } else {
                                matches!(source, CheckedOccurrenceSource::Long { .. })
                                    && emission.artifact().is_local()
                            }
                    })
                    .unwrap();
                for queries in [1, 2, 3, 4, 5, 8, 16, 32] {
                    let mut results = [0u128; 3];
                    for (arm, result) in results.iter_mut().enumerate() {
                        let mut samples = Vec::new();
                        for _ in 0..31 {
                            let closure =
                                NeededRecords::new(capture.graph(), snapshot, control).unwrap();
                            let start = Instant::now();
                            for _ in 0..queries {
                                let outcome = if arm == 2 {
                                    closure.adaptive_tier_for_test(emission, view, root)
                                } else {
                                    closure.tier_path_for_test(emission, view, root, arm == 1)
                                };
                                std::hint::black_box(outcome.unwrap());
                            }
                            samples.push(start.elapsed().as_nanos());
                        }
                        samples.sort_unstable();
                        *result = samples[15];
                    }
                    eprintln!("INDEX-CROSSOVER root={root} rows={} queries={queries} scan_ns={} index_ns={} adaptive_ns={}", if root {capture.graph().clauses().len()+capture.graph().links().len()} else {capture.graph().links().len()}, results[0], results[1], results[2]);
                }
            };
            if root {
                with_root_bucket_capture(units, |a, b, c, _| measure(a, b, c));
            } else {
                with_growing_transient_capture(units, measure);
            }
        }
    }
    for rows in [1, 2, 4] {
        with_growing_transient_capture(1, |capture, census, control| {
            capture.graph_mut_for_test().truncate_links_for_test(rows);
            capture.reseal_counts_for_test();
            let (snapshot, _, _, view) = census.planning_context();
            let (_, emission, _) = census
                .planning_records()
                .find(|(source, emission, admin)| {
                    !admin
                        && matches!(source, CheckedOccurrenceSource::Long { .. })
                        && emission.artifact().is_local()
                })
                .unwrap();
            for queries in [1, 2, 3, 4, 5, 8, 16, 32] {
                let mut results = [0u128; 3];
                for (arm, result) in results.iter_mut().enumerate() {
                    let mut samples = Vec::new();
                    for _ in 0..51 {
                        let closure =
                            NeededRecords::new(capture.graph(), snapshot, control).unwrap();
                        let start = Instant::now();
                        for _ in 0..queries {
                            std::hint::black_box(
                                if arm == 2 {
                                    closure.adaptive_tier_for_test(emission, view, false)
                                } else {
                                    closure.tier_path_for_test(emission, view, false, arm == 1)
                                }
                                .unwrap(),
                            );
                        }
                        samples.push(start.elapsed().as_nanos());
                    }
                    samples.sort_unstable();
                    *result = samples[25];
                }
                eprintln!("INDEX-CROSSOVER root=false rows={rows} queries={queries} scan_ns={} index_ns={} adaptive_ns={}", results[0], results[1], results[2]);
            }
        });
    }
}

#[test]
fn replay_plan_root_scan_refuses_an_emission_projected_as_a_positive_selector() {
    with_root_bucket_capture(8, |capture, census, control, _| {
        let (mut session, first, other_control) =
            prepared_script("(push 20)(assert true)(check-sat)");
        let dag = Dag::build(&first, &other_control).unwrap();
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let owner = checked_sat_owner(&first, &other_control, &dag);
        let (_, mut solver) = replay_pair(owner, &second, &other_control);
        let other_census = solver.checked_occurrences(&second).unwrap();
        let (_, _, _, view) = other_census.planning_context();
        let (snapshot, _, _, _) = census.planning_context();
        let (source, emission, _) = census
            .planning_records()
            .find(|(_, emission, _)| {
                emission
                    .semantic()
                    .iter()
                    .any(|lit| !lit.is_negated() && view.is_selector(lit.var()))
            })
            .expect("a query selector reuses the old emission's Boolean variable");
        let expected = Err(reference_rejected(ReplayIncompatibility::MissingRecipe));
        for indexed in [false, true] {
            let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
            assert_eq!(
                closure.tier_path_for_test(emission, view, true, indexed),
                expected
            );
        }
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        assert_eq!(
            reference_resolve(
                capture.graph(),
                control,
                &bindings,
                source,
                emission,
                view,
                &mut ReferenceCounters::default()
            ),
            expected
        );
        let foreign = ArtifactId::from_raw(u32::MAX - 1);
        assert!(!emission.ancestry_contains(foreign));
        for index in 0..capture.graph().clauses().len() {
            capture
                .graph_mut_for_test()
                .set_clause_artifact_to(index, foreign);
        }
        capture.graph_mut_for_test().truncate_links_for_test(0);
        capture.reseal_counts_for_test();
        for indexed in [false, true] {
            let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
            assert_eq!(
                closure.tier_path_for_test(emission, view, true, indexed),
                expected
            );
        }
    });
}

fn with_root_rows_capture(
    run: impl FnOnce(
        &mut CaptureCarrier,
        &CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
        &CheckControl,
        ClauseOrigin,
    ),
) {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (source, _emission, _) = census.planning_records().next().unwrap();
    assert!(matches!(source, CheckedOccurrenceSource::Unit { .. }));
    let (unit_row, ..) = plan_order_root_rows(&mut capture, &census, &control);
    let record = capture.graph().clauses()[unit_row].record;
    let ordinal = capture.graph().clauses()[unit_row].ordinal;
    let origin = ClauseOrigin { record, ordinal };
    run(&mut capture, &census, &control, origin);
}

#[test]
fn replay_plan_root_local_refusal_skips_membership_when_no_member() {
    with_root_rows_capture(|capture, census, control, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (_, emission, _) = census.planning_records().next().unwrap();
        for index in 0..capture.graph().clauses().len() {
            let graph = capture.graph_mut_for_test();
            graph.set_clause_record_to(index, origin.record);
            graph.set_clause_ordinal_to(index, origin.ordinal);
            graph.set_clause_artifact_to(index, ArtifactId::LOCAL);
        }
        capture.graph_mut_for_test().truncate_links_for_test(0);
        let start = capture.graph().clauses().len();
        capture.graph_mut_for_test().pad_clauses_for_test(start + 3);
        for index in start..start + 3 {
            let graph = capture.graph_mut_for_test();
            graph.set_clause_record_to(index, origin.record);
            graph.set_clause_ordinal_to(index, origin.ordinal);
            graph.set_clause_artifact_to(index, ArtifactId::LOCAL);
        }
        capture
            .graph_mut_for_test()
            .set_clause_record_to(start + 2, usize::MAX);
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
        let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        closure.root_index_for_test(view).unwrap();
        let result = closure.root_lookup_for_test(emission, view).unwrap_err();
        assert_eq!(
            result,
            reference_rejected(ReplayIncompatibility::MissingRecipe)
        );
        assert!(!closure.root_membership_is_cached_for_test(emission.artifact()));
    });
}

#[test]
fn replay_plan_root_local_refusal_loses_to_lower_member_refusal() {
    with_root_rows_capture(|capture, census, control, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (_, emission, _) = census.planning_records().next().unwrap();
        let unit_artifact = emission.artifact();
        let member_row = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .find(|(_, clause)| clause.artifact == unit_artifact)
            .map(|(index, _)| index)
            .expect("a Unit-artifact row survives plan_order_root_rows");
        capture
            .graph_mut_for_test()
            .set_clause_record_to(member_row, usize::MAX);
        let start = capture.graph().clauses().len();
        capture.graph_mut_for_test().pad_clauses_for_test(start + 3);
        for index in start..start + 3 {
            let graph = capture.graph_mut_for_test();
            graph.set_clause_record_to(index, origin.record);
            graph.set_clause_ordinal_to(index, origin.ordinal);
            graph.set_clause_artifact_to(index, ArtifactId::LOCAL);
        }
        capture
            .graph_mut_for_test()
            .set_clause_ordinal_to(start + 2, 999_999);
        capture.graph_mut_for_test().clear_normalizations_for_test();
        capture.reseal_counts_for_test();
        let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        closure.root_index_for_test(view).unwrap();
        let result = closure.root_lookup_for_test(emission, view).unwrap_err();
        assert_eq!(
            result,
            reference_rejected(ReplayIncompatibility::MissingRecipe)
        );
    });
}

fn stop_control_fixture() -> (
    std::rc::Rc<std::cell::Cell<usize>>,
    std::rc::Rc<std::cell::Cell<usize>>,
    crate::query::CheckLimits,
) {
    let ticks = std::rc::Rc::new(std::cell::Cell::new(0));
    let threshold = std::rc::Rc::new(std::cell::Cell::new(usize::MAX));
    let limits = crate::query::CheckLimits {
        timeout: Some(std::time::Duration::from_millis(500)),
        ..Default::default()
    };
    (ticks, threshold, limits)
}

fn clocked_control(
    limits: &crate::query::CheckLimits,
    ticks: &std::rc::Rc<std::cell::Cell<usize>>,
    threshold: &std::rc::Rc<std::cell::Cell<usize>>,
) -> CheckControl {
    let counter = std::rc::Rc::clone(ticks);
    let stop_at = std::rc::Rc::clone(threshold);
    CheckControl::with_test_clock(limits, move || {
        let next = counter.get() + 1;
        counter.set(next);
        if next >= stop_at.get() {
            std::time::Duration::from_secs(1)
        } else {
            std::time::Duration::ZERO
        }
    })
}

#[test]
fn replay_plan_root_membership_stop_is_not_cached_and_recovers() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    with_root_bucket_capture(16, |capture, census, _, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (_, emission, _) = census.planning_records().next().unwrap();
        let (ticks, threshold, limits) = stop_control_fixture();
        let control = clocked_control(&limits, &ticks, &threshold);
        let stopped =
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut));
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.root_index_for_test(view).unwrap();
        assert!(closure.root_index_is_cached_for_test());
        ticks.set(0);
        threshold.set(3);
        assert_eq!(closure.root_lookup_for_test(emission, view), Err(stopped));
        assert_eq!(ticks.get(), 3);
        assert!(!closure.root_membership_is_cached_for_test(emission.artifact()));
        threshold.set(usize::MAX);
        let live = clocked_control(&limits, &ticks, &threshold);
        let live_closure = NeededRecords::new(capture.graph(), snapshot, &live).unwrap();
        live_closure.root_index_for_test(view).unwrap();
        let recovered = live_closure.root_lookup_for_test(emission, view).unwrap();
        assert!(matches!(
            recovered,
            Some((o, ClauseDiscovery::RootConsequence, _)) if o == origin
        ));
    });
}

#[test]
fn replay_plan_root_merge_branch1_stop_leaves_body_uncached_and_recovers() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    with_root_bucket_capture(16, |capture, census, _, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (_, emission, _) = census.planning_records().next().unwrap();
        let (ticks, threshold, limits) = stop_control_fixture();
        let control = clocked_control(&limits, &ticks, &threshold);
        let stopped =
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut));
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.root_index_for_test(view).unwrap();
        ticks.set(0);
        threshold.set(4);
        assert_eq!(closure.root_lookup_for_test(emission, view), Err(stopped));
        assert_eq!(ticks.get(), 4);
        assert!(closure.root_membership_is_cached_for_test(emission.artifact()));
        assert!(!closure.root_body_cached_for_test(emission, view));
        threshold.set(usize::MAX);
        let live = clocked_control(&limits, &ticks, &threshold);
        let live_closure = NeededRecords::new(capture.graph(), snapshot, &live).unwrap();
        live_closure.root_index_for_test(view).unwrap();
        let recovered = live_closure.root_lookup_for_test(emission, view).unwrap();
        assert!(matches!(
            recovered,
            Some((o, ClauseDiscovery::RootConsequence, _)) if o == origin
        ));
    });
}

#[test]
fn replay_plan_root_merge_branch2_stop_leaves_body_uncached_and_recovers() {
    use super::super::super::structural_capture::CapturedTransientLink;
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    with_root_bucket_capture(16, |capture, census, _control, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (_, emission, _) = census.planning_records().next().unwrap();
        assert_eq!(emission.ancestry_ids().count(), 1);
        let handle = capture.graph().step_of_record(origin.record).unwrap();
        capture
            .graph_mut_for_test()
            .push_link_for_test(CapturedTransientLink {
                artifact: emission.artifact(),
                handle,
                record: origin.record,
                target: TransientLinkTarget::Clause(vec![Var(1000).pos()].into_boxed_slice()),
            });
        capture.reseal_counts_for_test();
        let (ticks, threshold, limits) = stop_control_fixture();
        let control = clocked_control(&limits, &ticks, &threshold);
        let stopped =
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut));
        let closure = NeededRecords::new(capture.graph(), snapshot, &control).unwrap();
        closure.root_index_for_test(view).unwrap();
        ticks.set(0);
        threshold.set(4);
        assert_eq!(closure.root_lookup_for_test(emission, view), Err(stopped));
        assert_eq!(ticks.get(), 4);
        assert!(closure.root_membership_is_cached_for_test(emission.artifact()));
        assert!(!closure.root_body_cached_for_test(emission, view));
        threshold.set(usize::MAX);
        let live = clocked_control(&limits, &ticks, &threshold);
        let live_closure = NeededRecords::new(capture.graph(), snapshot, &live).unwrap();
        live_closure.root_index_for_test(view).unwrap();
        let recovered = live_closure.root_lookup_for_test(emission, view).unwrap();
        assert!(matches!(
            recovered,
            Some((o, ClauseDiscovery::RootConsequence, _)) if o == origin
        ));
    });
}

#[test]
fn replay_plan_fresh_root_plan_reads_changed_capture_rows() {
    with_root_bucket_capture(4, |capture, census, control, origin| {
        let (snapshot, _, _, view) = census.planning_context();
        let (source, emission, _) = census.planning_records().next().unwrap();
        let first = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        assert_eq!(
            first.root_lookup_for_test(emission, view),
            Ok(Some((
                origin,
                ClauseDiscovery::RootConsequence,
                vec![ArtifactId::LOCAL]
            )))
        );
        drop(first);
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let other = capture
            .graph()
            .clauses()
            .iter()
            .find_map(|row| {
                let candidate = ClauseOrigin {
                    record: row.record,
                    ordinal: row.ordinal,
                };
                let body = reference_body(
                    capture.graph(),
                    &bindings,
                    &mut ReferenceCounters::default(),
                    candidate,
                )
                .ok()?;
                reference_same_body(
                    &body,
                    emission.semantic(),
                    view,
                    &mut ReferenceCounters::default(),
                )
                .ok()
                .filter(|same| !*same)
                .map(|_| candidate)
            })
            .expect("a second valid native captured body exists");
        let local_positions: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .enumerate()
            .filter_map(|(position, row)| row.artifact.is_local().then_some(position))
            .collect();
        assert_eq!(local_positions.len(), 4);
        for position in local_positions {
            let graph = capture.graph_mut_for_test();
            graph.set_clause_record_to(position, other.record);
            graph.set_clause_ordinal_to(position, other.ordinal);
        }
        capture.reseal_counts_for_test();
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let expected = reference_resolve(
            capture.graph(),
            control,
            &bindings,
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(expected, Ok(None));
        let direct = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        assert_eq!(
            direct.tier_path_for_test(emission, view, true, false),
            expected
        );
        let next = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        assert_eq!(next.root_lookup_for_test(emission, view), expected);
        let adaptive = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        for _ in 0..5 {
            assert_eq!(
                adaptive.adaptive_tier_for_test(emission, view, true),
                expected
            );
        }
    });
}

#[test]
fn replay_plan_transient_lazy_projections_keep_distinct_queries_before_and_after_switch() {
    with_growing_transient_capture(2, |capture, census, control| {
        let (snapshot, _, _, view) = census.planning_context();
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let mut bodies = FxHashSet::default();
        let queries: Vec<_> = census
            .planning_records()
            .filter(|(source, emission, administrative)| {
                !administrative
                    && emission.artifact().is_local()
                    && matches!(source, CheckedOccurrenceSource::Long { .. })
            })
            .filter(|(_, emission, _)| bodies.insert(canonical_clause(emission.semantic())))
            .collect();
        assert!(
            queries.len() >= 4,
            "four distinct native Long queries are required"
        );
        assert!(bodies.len() >= 2, "the query projections must differ");
        let expected: Vec<_> = queries
            .iter()
            .map(|(source, emission, _)| {
                reference_resolve(
                    capture.graph(),
                    control,
                    &bindings,
                    *source,
                    emission,
                    view,
                    &mut ReferenceCounters::default(),
                )
            })
            .collect();
        assert!(expected
            .iter()
            .all(|result| matches!(result, Ok(Some((_, ClauseDiscovery::Transient, _))))));
        let direct = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        let indexed = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        let adaptive = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        for pass in 0..2 {
            for (query, ((_, emission, _), expected)) in queries.iter().zip(&expected).enumerate() {
                assert_eq!(
                    direct.tier_path_for_test(emission, view, false, false),
                    *expected,
                    "direct pass={pass} query={query} body={:?}",
                    emission.semantic()
                );
                assert_eq!(
                    indexed.tier_path_for_test(emission, view, false, true),
                    *expected,
                    "indexed pass={pass} query={query} body={:?}",
                    emission.semantic()
                );
                assert_eq!(
                    adaptive.adaptive_tier_for_test(emission, view, false),
                    *expected,
                    "adaptive pass={pass} query={query} body={:?}",
                    emission.semantic()
                );
                assert_eq!(
                    adaptive.transient_index_is_cached_for_test(),
                    pass > 0 || query >= 3
                );
            }
        }
    });
}

#[test]
fn replay_plan_transient_index_keeps_source_semantic_body_in_its_key() {
    with_growing_transient_capture(1, |capture, census, control| {
        let (snapshot, _, _, view) = census.planning_context();
        let (source, emission, _) = census
            .planning_records()
            .find(|(source, emission, administrative)| {
                !administrative
                    && emission.artifact().is_local()
                    && matches!(source, CheckedOccurrenceSource::Long { .. })
            })
            .expect("the native XOR capture has a local long occurrence");
        let bindings = reference_bindings(capture.graph(), control).unwrap();
        let link_position = capture
            .graph()
            .links()
            .iter()
            .position(|link| {
                let target = match &link.target {
                    TransientLinkTarget::Clause(body) => body.as_ref(),
                    TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
                };
                link.artifact == emission.artifact()
                    && reference_same_body(
                        target,
                        emission.raw(),
                        view,
                        &mut ReferenceCounters::default(),
                    )
                    .unwrap()
            })
            .expect("the occurrence has its own raw-matching transient link");
        let original_record = capture.graph().links()[link_position].record;
        let donor_record = capture
            .graph()
            .links()
            .iter()
            .find_map(|link| {
                let body = reference_body(
                    capture.graph(),
                    &bindings,
                    &mut ReferenceCounters::default(),
                    ClauseOrigin {
                        record: link.record,
                        ordinal: 0,
                    },
                )
                .unwrap();
                (!reference_same_body(
                    &body,
                    emission.semantic(),
                    view,
                    &mut ReferenceCounters::default(),
                )
                .unwrap())
                .then_some(link.record)
            })
            .expect("another native XOR link has a different source semantic body");
        assert_ne!(original_record, donor_record);
        let intact = reference_resolve(
            capture.graph(),
            control,
            &bindings,
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        )
        .unwrap()
        .expect("the intact fixture resolves through its matching source");
        assert_eq!(intact.0.record, original_record);
        assert_eq!(intact.1, ClauseDiscovery::Transient);
        let raw_target = match &capture.graph().links()[link_position].target {
            TransientLinkTarget::Clause(body) => TransientLinkTarget::Clause(body.clone()),
            TransientLinkTarget::RootUnit(literal) => TransientLinkTarget::RootUnit(*literal),
        };
        let artifact = capture.graph().links()[link_position].artifact;
        let handle = capture.graph().links()[link_position].handle;

        // Retain the physical target and its ownership; corrupt only which
        // existing, valid source record the captured link names.
        capture.graph_mut_for_test().links_mut_for_test()[link_position].record = donor_record;
        assert_eq!(capture.graph().links()[link_position].target, raw_target);
        assert_eq!(capture.graph().links()[link_position].artifact, artifact);
        assert_eq!(capture.graph().links()[link_position].handle, handle);
        capture.validate(view.transaction()).unwrap();

        let expected = reference_resolve(
            capture.graph(),
            control,
            &bindings,
            source,
            emission,
            view,
            &mut ReferenceCounters::default(),
        );
        assert_eq!(expected, Ok(None));
        for indexed in [false, true] {
            let closure = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
            assert_eq!(
                closure.tier_path_for_test(emission, view, false, indexed),
                expected,
                "indexed={indexed}: matching raw target cannot replace source semantic equality"
            );
        }
        let adaptive = NeededRecords::new(capture.graph(), snapshot, control).unwrap();
        for number in 1..=5 {
            assert_eq!(
                adaptive.adaptive_tier_for_test(emission, view, false),
                expected,
                "lookup {number}: semantic mismatch survives index activation"
            );
            assert_eq!(adaptive.transient_index_is_cached_for_test(), number >= 4);
        }
        let inputs = [(source, &**emission); 5];
        let indexed = NeededRecords::resolve_indexed_sequence_for_test(
            capture.graph(),
            snapshot,
            control,
            &inputs,
            view,
        )
        .unwrap();
        assert!(indexed.iter().all(|result| *result == expected));
        match ReplayPlan::build(capture, census) {
            Err(error) => assert_eq!(
                error,
                reference_rejected(ReplayIncompatibility::MissingRecipe)
            ),
            Ok(_) => panic!("a raw-matching link with the wrong semantic source must refuse"),
        }
    });
}
