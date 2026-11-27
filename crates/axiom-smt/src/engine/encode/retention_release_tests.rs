// Retention bookkeeping on real retained checks: the capture's store events and
// deletion counts after a reducing check, and a retirement purge against a fresh
// capture.

use super::replay_plan_tests::replay_pair;
use super::retention_reference_tests::{run_first, sat_drop_fixture};
use super::*;
use crate::engine::encode::structural_capture::{
    IntroductionRecipe, StructuralCapture, TransientLinkTarget,
};

fn clause_link_handles(cap: &StructuralCapture) -> Vec<crate::certify::AcceptedStepId> {
    cap.links()
        .iter()
        .filter(|link| matches!(link.target, TransientLinkTarget::Clause(_)))
        .map(|link| link.handle)
        .collect()
}

#[test]
fn duplicate_long_recapture_delete_then_plan() {
    for disabled in [true, false] {
        super::structural_capture::set_release_disabled(disabled);
        eprintln!("release_disabled={disabled}");

        use crate::engine::encode::replay_approval::{recapture_approvals, recapture_records};
        use crate::engine::encode::replay_plan::ReplayPlan;
        use crate::engine::encode::structural_capture::CaptureStorage;
        use crate::engine::sat::retained::CheckedOccurrenceSource;
        const FIRST: &str = concat!(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)",
            "(declare-const u Bool)(declare-const v Bool)",
            "(declare-const x Bool)(declare-const y Bool)(declare-const escape Bool)",
            "(define-fun g1 () Bool (and p (and (or (not p) q) (or (not p) (not q)))))",
            "(define-fun g2 () Bool (and u (and (or (not u) v) (or (not u) (not v)))))",
            "(define-fun g3 () Bool (and x (and (or (not x) y) (or (not x) (not y)))))",
            "(assert (or escape g1 g2 (not g3)))",
            "(assert (or escape (not g1) (not g2) g3))(check-sat)"
        );
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let gate_ids = ["p", "u", "x"].map(|name| (0..dag.len() as u32).find(|&id| {
        matches!(dag.node(id).operator, Operator::And) && dag.args(id).len() == 2 && first.term(dag.node(dag.args(id)[0]).term).is_some_and(|child| matches!(child.operator, Operator::Apply(d) if first.declaration(d).unwrap().name == name))
    }).unwrap());
        // Independent local-definition entailment for the redundant source below.
        {
            let mut check = checked_producer_with_retention::<()>(&first, &control, &dag);
            check.encode(&control).unwrap();
            check.bind_certificate_nodes();
            let one = check.lit(gate_ids[0]);
            assert!(matches!(
                check.solver.solve(&[one], &mut || false),
                SolveResult::Unsat
            ));
        }
        let (owner, body) = {
            let mut encoder =
                checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
            encoder.encode(&control).unwrap();
            encoder.bind_certificate_nodes();
            let body = gate_ids.map(|id| !encoder.lit(id));
            encoder
                .solver
                .admit_redundant_clause_for_test(&body)
                .unwrap();
            let activation = encoder.solver.certificate.activation_prefix();
            assert!(matches!(
                encoder.solver.solve(&activation, &mut || false),
                SolveResult::Sat
            ));
            // Two valid physical copies, one accepted producer; both initial consumers are recorded.
            encoder
                .solver
                .duplicate_transient_store_for_test(&body, ArtifactId::LOCAL);
            encoder
                .solver
                .certificate
                .structural_capture
                .add_same_producer_store_for_test(&body, ArtifactId::LOCAL);
            assert_eq!(
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .live_store_events_for_test(&body, ArtifactId::LOCAL),
                Some(2)
            );
            encoder
                .solver
                .certificate
                .structural_capture
                .audit_structure(&first, &control)
                .unwrap();
            let truth = encoder.true_lit;
            (
                RetainedEngine::from_solver(encoder.engine.0.solver, truth),
                body,
            )
        };
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        {
            let mut census = solver.checked_occurrences(&second).unwrap();
            let native_count = census
                .planning_records()
                .filter(|(source, emission, _)| {
                    matches!(source, CheckedOccurrenceSource::Long { role: 1, .. })
                        && canonical_clause(emission.raw()) == canonical_clause(&body)
                })
                .count();
            assert_eq!(native_count, 2);
            let plan = ReplayPlan::build(&capture, &census).unwrap();
            let receipts =
                recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
            recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
            let graph = &census.certificate().structural_capture;
            graph.audit_structure(&second, &control).unwrap();
            eprintln!(
                "native duplicates={native_count}; recaptured store events={:?}",
                graph.live_store_events_for_test(&body, ArtifactId::LOCAL)
            );
        }
        solver
            .solver_mut_for_store_deletion_test()
            .delete_one_matching_long_for_test(&body);
        let mut later = solver.checked_occurrences(&second).unwrap();
        let count = later
            .planning_records()
            .filter(|(source, emission, _)| {
                matches!(source, CheckedOccurrenceSource::Long { role: 1, .. })
                    && canonical_clause(emission.raw()) == canonical_clause(&body)
            })
            .count();
        assert_eq!(count, 1);
        let plan = later.plan_recapture_for_test();
        let graph = &later.certificate().structural_capture;
        graph.audit_structure(&second, &control).unwrap();
        eprintln!("after one native deletion: live duplicates={count}; producer links={}; later plan={:?}", graph.links().iter().filter(|link| matches!(&link.target, TransientLinkTarget::Clause(raw) if canonical_clause(raw) == canonical_clause(&body))).count(), plan.as_ref().err());
        assert!(
            plan.is_ok(),
            "surviving native duplicate needs its replay producer: {:?}",
            plan.as_ref().err()
        );

        super::structural_capture::set_release_disabled(false);
    }
}

#[test]
fn binary_mirror_recapture_accounts_physical_duplicates() {
    for copies in [1, 2] {
        use crate::engine::encode::replay_approval::{recapture_approvals, recapture_records};
        use crate::engine::encode::replay_plan::ReplayPlan;
        use crate::engine::encode::structural_capture::CaptureStorage;
        use crate::engine::sat::retained::CheckedOccurrenceSource;
        const FIRST: &str = concat!(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)",
            "(declare-const u Bool)(declare-const v Bool)",
            "(declare-const x Bool)(declare-const y Bool)(declare-const escape Bool)",
            "(define-fun g1 () Bool (and p (and (or (not p) q) (or (not p) (not q)))))",
            "(define-fun g2 () Bool (and u (and (or (not u) v) (or (not u) (not v)))))",
            "(define-fun g3 () Bool (and x (and (or (not x) y) (or (not x) (not y)))))",
            "(assert (or escape g1 g2 (not g3)))",
            "(assert (or escape (not g1) (not g2) g3))(check-sat)"
        );
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let gate_ids = ["p", "u", "x"].map(|name| (0..dag.len() as u32).find(|&id| {
        matches!(dag.node(id).operator, Operator::And) && dag.args(id).len() == 2 && first.term(dag.node(dag.args(id)[0]).term).is_some_and(|child| matches!(child.operator, Operator::Apply(d) if first.declaration(d).unwrap().name == name))
    }).unwrap());
        // Independent local-definition entailment for the redundant source below.
        {
            let mut check = checked_producer_with_retention::<()>(&first, &control, &dag);
            check.encode(&control).unwrap();
            check.bind_certificate_nodes();
            let one = check.lit(gate_ids[0]);
            assert!(matches!(
                check.solver.solve(&[one], &mut || false),
                SolveResult::Unsat
            ));
        }
        let (owner, body) = {
            let mut encoder =
                checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
            encoder.encode(&control).unwrap();
            encoder.bind_certificate_nodes();
            let body: Vec<_> = gate_ids[..2].iter().map(|id| !encoder.lit(*id)).collect();
            encoder
                .solver
                .admit_redundant_clause_for_test(&body)
                .unwrap();
            let activation = encoder.solver.certificate.activation_prefix();
            assert!(matches!(
                encoder.solver.solve(&activation, &mut || false),
                SolveResult::Sat
            ));
            // Two valid physical copies, one accepted producer; both initial consumers are recorded.
            if copies == 2 {
                encoder
                    .solver
                    .duplicate_transient_store_for_test(&body, ArtifactId::LOCAL);
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .add_same_producer_store_for_test(&body, ArtifactId::LOCAL);
            }
            assert_eq!(
                encoder
                    .solver
                    .certificate
                    .structural_capture
                    .live_store_events_for_test(&body, ArtifactId::LOCAL),
                Some(copies)
            );
            encoder
                .solver
                .certificate
                .structural_capture
                .audit_structure(&first, &control)
                .unwrap();
            let truth = encoder.true_lit;
            (
                RetainedEngine::from_solver(encoder.engine.0.solver, truth),
                body,
            )
        };
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        {
            let mut census = solver.checked_occurrences(&second).unwrap();
            let native_count = census
                .planning_records()
                .filter(|(source, emission, _)| {
                    matches!(source, CheckedOccurrenceSource::Binary { .. })
                        && canonical_clause(emission.raw()) == canonical_clause(&body)
                })
                .count();
            assert_eq!(native_count, 2 * copies);
            let owners = census
            .planning_records()
            .filter(|(source, emission, _)| {
                canonical_clause(emission.raw()) == canonical_clause(&body)
                    && matches!(source, CheckedOccurrenceSource::Binary { bucket, .. } if *bucket == *body.iter().min().unwrap())
            })
            .count();
            assert_eq!(owners, copies);
            eprintln!("physical copies={copies}; binary native mirror emissions={native_count}; actual physical owners={owners}");
            let plan = ReplayPlan::build(&capture, &census).unwrap();
            let receipts =
                recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
            recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
            let graph = &census.certificate().structural_capture;
            graph.audit_structure(&second, &control).unwrap();
            eprintln!(
                "native duplicates={native_count}; recaptured store events={:?}",
                graph.live_store_events_for_test(&body, ArtifactId::LOCAL)
            );
            assert_eq!(
                graph.live_store_events_for_test(&body, ArtifactId::LOCAL),
                Some(copies)
            );
        }
    }
}

#[test]
fn root_reason_replay_after_source_deletion() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use crate::engine::encode::structural_capture::{set_release_disabled, CaptureStorage};
    use crate::engine::sat::retained::CheckedOccurrenceSource;

    const FIRST: &str = concat!(
        "(set-logic QF_UF)",
        "(declare-const p Bool)(declare-const q Bool)",
        "(declare-const u Bool)(declare-const v Bool)",
        "(declare-const x Bool)(declare-const y Bool)(declare-const escape Bool)",
        "(define-fun g1 () Bool (and p (and (or (not p) q) (or (not p) (not q)))))",
        "(define-fun g2 () Bool (and u (and (or (not u) v) (or (not u) (not v)))))",
        "(define-fun g3 () Bool (and x (and (or (not x) y) (or (not x) (not y)))))",
        "(assert (or escape g1 g2 (not g3)))",
        "(assert (or escape (not g1) (not g2) g3))(check-sat)"
    );

    fn gates(snapshot: &QuerySnapshot, dag: &Dag) -> [u32; 3] {
        ["p", "u", "x"].map(|name| {
            (0..dag.len() as u32)
                .find(|&id| {
                    matches!(dag.node(id).operator, Operator::And)
                        && dag.args(id).len() == 2
                        && snapshot
                            .term(dag.node(dag.args(id)[0]).term)
                            .is_some_and(|child| {
                                matches!(child.operator, Operator::Apply(d)
                                    if snapshot.declaration(d).unwrap().name == name)
                            })
                })
                .expect("contradictory conjunction remains encoded")
        })
    }

    let (_session, snapshot, control) = prepared_script(FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let gate_ids = gates(&snapshot, &dag);
    for case in 0..3 {
        let mut encoder = checked_producer_with_retention::<()>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        let [one, two, three] = gate_ids.map(|id| encoder.lit(id));
        let assumptions = match case {
            0 => vec![one],
            1 => vec![two],
            _ => vec![!one, !two, three],
        };
        assert!(
            matches!(
                encoder.solver.solve(&assumptions, &mut || false),
                SolveResult::Unsat
            ),
            "the injected redundant clauses follow from local definitions, case={case}"
        );
    }

    for disabled in [true, false] {
        set_release_disabled(disabled);
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let (owner, three, source, source_kept) =
            {
                let mut encoder =
                    checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
                encoder.encode(&control).unwrap();
                encoder.bind_certificate_nodes();
                let [one, two, three] = gates(&first, &dag).map(|id| encoder.lit(id));
                let source = [!three, one, two];
                for body in [
                    source,
                    [!three, !one, two],
                    [!three, one, !two],
                    [!three, !one, !two],
                ] {
                    encoder
                        .solver
                        .admit_redundant_clause_for_test(&body)
                        .unwrap();
                }
                for literal in [!one, !two] {
                    encoder
                        .solver
                        .admit_redundant_clause_for_test(&[literal])
                        .unwrap();
                }
                encoder.solver.propagate_redundant_roots_for_test();
                assert!(
                    encoder.solver.root_sources_for_test().iter().any(
                        |(literal, artifact, body)| {
                            *literal == !three
                                && artifact.is_local()
                                && canonical_clause(body) == canonical_clause(&source)
                        }
                    ),
                    "the root retains the learned long clause as its source"
                );
                for _ in 0..4 {
                    encoder.solver.reduce();
                }
                assert!(
                    encoder
                        .solver
                        .transient_clause_artifact_for_test(&source)
                        .is_none(),
                    "ordinary reduction deletes the source clause"
                );
                let activation = encoder.solver.certificate.activation_prefix();
                assert!(matches!(
                    encoder.solver.solve(&activation, &mut || false),
                    SolveResult::Sat
                ));
                let graph = &encoder.solver.certificate.structural_capture;
                graph
                    .audit_structure(&first, &control)
                    .expect("released capture still audits");
                let source_kept = graph.links().iter().any(|link| {
                    matches!(&link.target, TransientLinkTarget::Clause(body)
                if canonical_clause(body) == canonical_clause(&source))
                });
                assert!(
                    source_kept,
                    "a live root pins its source in either release mode"
                );
                let truth = encoder.true_lit;
                let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
                (owner, three, source, source_kept)
            };
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        let census = solver.checked_occurrences(&second).unwrap();
        assert!(
            census.planning_records().any(|(role, emission, _)| {
                matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
                    && canonical_clause(emission.raw()) == canonical_clause(&source)
            }),
            "the second census still requires the deleted source's exact body"
        );
        let plan = ReplayPlan::build(&capture, &census);
        eprintln!(
            "root source release_disabled={disabled} kept={source_kept} plan={:?}",
            plan.as_ref().err()
        );
        assert!(
            plan.is_ok(),
            "a surviving root reason requires replayable evidence: {:?}",
            plan.as_ref().err()
        );
        set_release_disabled(false);
    }
}

#[test]
fn searched_release_preserves_second_check_closure_fingerprint() {
    use super::retention_fingerprint_tests::closure_fingerprint;
    use crate::engine::encode::replay_plan::ReplayPlan;
    use crate::engine::encode::structural_capture::set_release_disabled;
    let mut fingerprints = Vec::new();
    for disabled in [true, false] {
        set_release_disabled(disabled);
        let (mut session, first, control) = prepared_script(&sat_drop_fixture());
        let dag = Dag::build(&first, &control).unwrap();
        let (owner, _) = run_first(&first, &control, &dag, Some(true));
        assert!(owner.solver.stats().conflicts > 1_000);
        assert!(owner.solver.stats().reductions > 0);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        capture.graph().audit_structure(&second, &control).unwrap();
        let census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census)
            .expect("every surviving occurrence and its dependencies resolve");
        for (index, (_, _, administrative)) in census.planning_records().enumerate() {
            assert_eq!(plan.occurrences[index].is_some(), !administrative);
        }
        fingerprints.push(closure_fingerprint(capture.graph(), &plan, &census));
        set_release_disabled(false);
    }
    assert_eq!(
        fingerprints[0], fingerprints[1],
        "release preserves the second check's complete replay closure"
    );
}

/// A retained checked first check that reduces. From the
/// capture after the check: signals > 0; dead records > 0 and every dead
/// record index names a TrustedLearned or Theory record; the live store
/// events equal the stored Clause links whose clause is still in the
/// database; and dead plus live accounts for every stored Clause link.
#[test]
fn retained_check_counts_stores_and_deletions_end_to_end() {
    let _recording = super::super::super::enable_history_recording();
    let script = sat_drop_fixture();
    let (_session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, _stats) = run_first(&snapshot, &control, &dag, Some(true));
    let cap = &owner.solver.certificate.structural_capture;

    let signals = cap.signals();
    assert!(signals > 0, "the reducing check must signal deletions");
    assert!(
        cap.dead_records() > 0,
        "the reducing check must retire stored records"
    );

    for recipe in cap.dead_recipes() {
        assert!(
            matches!(
                recipe.recipe,
                IntroductionRecipe::TrustedLearned { .. } | IntroductionRecipe::Theory(_)
            ),
            "a released recipe is not TrustedLearned/Theory: {:?}",
            recipe.recipe
        );
    }

    let clause_links = clause_link_handles(cap);
    for link in cap.links().iter() {
        let TransientLinkTarget::Clause(body) = &link.target else {
            continue;
        };
        assert_eq!(
            cap.live_store_events_for_test(body, link.artifact),
            Some(1),
            "a Clause link must be backed by its live store event"
        );
    }
    assert!(
        cap.dead_recipes().len() == cap.dead_records(),
        "one retired event releases one recipe in this fixture"
    );
    assert_eq!(
        cap.live_store_events(),
        clause_links.len(),
        "live store events must equal the Clause links still in the database"
    );
    assert_eq!(
        cap.live_store_events() + cap.dead_records(),
        clause_links.len() + cap.dead_recipes().len(),
        "dead plus live must account for every stored Clause link"
    );

    eprintln!(
        "retained check: signals={} dead={} live_events={} clause_links={} (live={})",
        signals,
        cap.dead_records(),
        cap.live_store_events(),
        clause_links.len() + cap.dead_recipes().len(),
        clause_links.len()
    );
    drop(owner);
}

/// The retirement purge reaches delete_clause on a fresh sink. On a
/// retained fixture whose scoped learned clauses expire at the pop second
/// check, the purge runs against the fresh capture: it retires nothing (the
/// fresh capture holds no store events) and counts nothing, while still
/// receiving the deletion signals of the clauses it deletes.
#[test]
fn retirement_purge_on_fresh_sink_counts_nothing() {
    use super::retention_reference_tests::scoped_fixture;
    let script = scoped_fixture();
    let (mut session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, _stats) = run_first(&snapshot, &control, &dag, Some(false));
    let (second, _second_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (_capture, mut solver) = replay_pair(owner, &second, &control);
    let fresh = &solver.certificate().structural_capture;
    eprintln!(
        "fresh capture after purge: signals={} dead={} live_events={}",
        fresh.signals(),
        fresh.dead_records(),
        fresh.live_store_events()
    );
    assert!(
        fresh.signals() > 0,
        "the purge must reach the fresh sink with the deleted clauses' signals"
    );
    assert_eq!(
        fresh.dead_records(),
        0,
        "a fresh sink holds no store events, so nothing retires"
    );
    assert_eq!(
        fresh.live_store_events(),
        0,
        "a fresh sink holds no live store events"
    );
}

/// t7: a check that reduces at least twice and holds a learned binary clause: at the
/// end the clause's store event is still live, its record is not retired, and no
/// deletion signal named its body. The root-unit half of the same invariant rides on
/// the production hook driven by the controlled fixture: in a natural checked check
/// the encoder's identity handling leaves no level-zero egraph atom to propagate
/// (sat_drop, scoped, and a theory-extended variant all ran with zero level-zero
/// theory propagations and zero root explanations), so `root_unit_reason` to
/// `link_root_theory_unit` is driven the way `structural_link_root_theory_unit`
/// drives it.
#[test]
fn root_unit_and_binary_links_stay_live_across_reductions() {
    let _recording = super::super::super::enable_history_recording();
    // The reducing check holding the learned binary clause.
    let script = sat_drop_fixture().replace(
        "(check-sat)",
        concat!(
            "(declare-const binary_consequence Bool)(declare-const binary_trigger Bool)",
            "(assert (or binary_consequence (not binary_trigger)))",
            "(assert (or (not binary_consequence) (not binary_trigger)))(check-sat)",
        ),
    );
    let (_session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let implication = dag.assertions[dag.assertions.len() - 2];
    let not_trigger = dag.args(implication)[1];
    let trigger = encoder.lit(dag.args(not_trigger)[0]);
    let activation = encoder.solver.certificate.activation_prefix();
    encoder.solver.learn_decision_for_test(&activation, trigger);
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        crate::engine::sat::SolveResult::Sat
    ));
    let true_lit = encoder.true_lit;
    let owner: RetainedEngine<RetainedCheckingCertificate<'_>> =
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    assert!(
        owner.solver.stats().reductions >= 2,
        "the check must reduce at least twice: {}",
        owner.solver.stats().reductions
    );
    let cap = &owner.solver.certificate.structural_capture;
    let dead: Vec<crate::certify::AcceptedStepId> = cap
        .dead_recipes()
        .iter()
        .map(|recipe| recipe.handle)
        .collect();
    let binaries: Vec<_> = cap
        .links()
        .iter()
        .filter(|link| matches!(&link.target, TransientLinkTarget::Clause(body) if body.len() == 2))
        .collect();
    assert!(
        !binaries.is_empty(),
        "the reducing check must hold a stored learned binary clause"
    );
    for link in &binaries {
        assert!(
            !dead.contains(&link.handle),
            "the binary clause's recipe must stay live"
        );
        let TransientLinkTarget::Clause(body) = &link.target else {
            unreachable!()
        };
        assert_eq!(
            cap.live_store_events_for_test(body, link.artifact),
            Some(1),
            "the binary clause's store event must survive unretired"
        );
    }

    // The root unit: a theory-implied atom assigned at level zero links its
    // explanation record with a RootUnit target.
    const ROOT_UNIT_VAR: Var = Var(17);
    const ROOT_UNIT_ALT: Var = Var(20);
    const STRUCTURAL_TRUTH_VAR: Var = Var(22);
    let root_script =
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const q Bool)(assert (or (= a a) q))(check-sat)";
    let (_session, root_snapshot, root_control) = prepared_script(root_script);
    let root = root_snapshot
        .term(root_snapshot.assertions()[0].term)
        .unwrap();
    let equality = root.arguments[0];
    let alternative = root.arguments[1];
    let operand = root_snapshot.term(equality).unwrap().arguments[0];
    let mut fixture =
        super::super::structural_link_controlled_tests::fixture(&root_snapshot, &root_control);
    fixture.atom(&root_snapshot, ROOT_UNIT_VAR, equality);
    fixture.atom(&root_snapshot, ROOT_UNIT_ALT, alternative);
    let euf = fixture.solver.theory_mut();
    let a = euf.app(crate::engine::euf::FuncId(0), &[]);
    euf.bind_certificate_node(
        a,
        crate::certify::QfUfNode::Term(TermRef::Original(operand)),
    );
    euf.register_eq(ROOT_UNIT_VAR, a, a);
    let truth = euf.true_node();
    euf.register_bool(STRUCTURAL_TRUTH_VAR, truth);
    fixture.solver.set_theory_var(STRUCTURAL_TRUTH_VAR);
    fixture.root(
        &root_snapshot,
        0,
        &[ROOT_UNIT_VAR.pos(), ROOT_UNIT_ALT.pos()],
    );
    assert!(fixture.solver.certificate.ready_for_search());
    let activation = fixture.solver.certificate.activation_prefix();
    let answer = fixture.solver.solve(&activation, &mut || false);
    assert!(
        matches!(answer, SolveResult::Sat),
        "{:?}",
        fixture.solver.unknown_reason()
    );
    let cap = &fixture.solver.certificate.structural_capture;
    let dead: Vec<crate::certify::AcceptedStepId> = cap
        .dead_recipes()
        .iter()
        .map(|recipe| recipe.handle)
        .collect();
    let link = cap
        .links()
        .iter()
        .find(|link| {
            matches!(&link.target, TransientLinkTarget::RootUnit(unit) if *unit == ROOT_UNIT_VAR.pos())
        })
        .expect("the root unit link must exist");
    assert!(
        !dead.contains(&link.handle),
        "the root unit link's recipe must stay live"
    );
}

// A composed level-zero root keeps its accepted source recipe after ordinary source
// deletion, native second-check recapture, and sealing the third check's capture.
#[test]
fn composed_root_source_recipe_survives_native_deletion_and_recapture() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use crate::engine::encode::structural_capture::{set_release_disabled, CaptureStorage};
    use crate::engine::sat::retained::CheckedOccurrenceSource;

    const FIRST: &str = concat!(
        "(set-logic QF_UF)",
        "(declare-const p Bool)(declare-const q Bool)",
        "(declare-const u Bool)(declare-const v Bool)",
        "(declare-const x Bool)(declare-const y Bool)(declare-const escape Bool)",
        "(define-fun g1 () Bool (and p (and (or (not p) q) (or (not p) (not q)))))",
        "(define-fun g2 () Bool (and u (and (or (not u) v) (or (not u) (not v)))))",
        "(define-fun g3 () Bool (and x (and (or (not x) y) (or (not x) (not y)))))",
        "(assert (or escape g1 g2 (not g3)))",
        "(assert (or escape (not g1) (not g2) g3))(check-sat)"
    );

    fn gates(snapshot: &QuerySnapshot, dag: &Dag) -> [u32; 3] {
        ["p", "u", "x"].map(|name| {
            (0..dag.len() as u32)
                .find(|&id| {
                    matches!(dag.node(id).operator, Operator::And)
                        && dag.args(id).len() == 2
                        && snapshot
                            .term(dag.node(dag.args(id)[0]).term)
                            .is_some_and(|child| {
                                matches!(child.operator, Operator::Apply(d)
                                    if snapshot.declaration(d).unwrap().name == name)
                            })
                })
                .expect("contradictory conjunction remains encoded")
        })
    }

    let (_session, snapshot, control) = prepared_script(FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let gate_ids = gates(&snapshot, &dag);
    for case in 0..3 {
        let mut encoder = checked_producer_with_retention::<()>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        let [one, two, three] = gate_ids.map(|id| encoder.lit(id));
        let assumptions = match case {
            0 => vec![one],
            1 => vec![two],
            _ => vec![!one, !two, three],
        };
        assert!(
            matches!(
                encoder.solver.solve(&assumptions, &mut || false),
                SolveResult::Unsat
            ),
            "the injected redundant clauses follow from local definitions, case={case}"
        );
    }

    for disabled in [true, false] {
        set_release_disabled(disabled);
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let (owner, three, source, source_recipe, truth) =
            {
                let mut encoder =
                    checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
                encoder.encode(&control).unwrap();
                encoder.bind_certificate_nodes();
                let [one, two, three] = gates(&first, &dag).map(|id| encoder.lit(id));
                let source = [!three, one, two];
                let named_source = encoder
                    .solver
                    .admit_artifact(
                        &first,
                        crate::engine::artifact::ArtifactMeta::new(
                            crate::engine::artifact::PassDiscipline::Local,
                            crate::engine::artifact::ProvenanceSet::for_snapshot(
                                [first.assertions()[0].id],
                                &first,
                            )
                            .unwrap(),
                            crate::engine::artifact::ValidityContext::Local,
                        )
                        .unwrap(),
                    )
                    .unwrap();
                let source_artifact = named_source;
                for body in [
                    source,
                    [!three, !one, two],
                    [!three, one, !two],
                    [!three, !one, !two],
                ] {
                    encoder
                        .solver
                        .admit_redundant_with_artifact_for_test(&body, source_artifact)
                        .unwrap();
                }
                let named = encoder
                    .solver
                    .admit_artifact(
                        &first,
                        crate::engine::artifact::ArtifactMeta::new(
                            crate::engine::artifact::PassDiscipline::Local,
                            crate::engine::artifact::ProvenanceSet::for_snapshot(
                                [first.assertions()[1].id],
                                &first,
                            )
                            .unwrap(),
                            crate::engine::artifact::ValidityContext::Local,
                        )
                        .unwrap(),
                    )
                    .unwrap();
                for literal in [!one, !two] {
                    encoder
                        .solver
                        .admit_redundant_with_artifact_for_test(&[literal], named)
                        .unwrap();
                }
                encoder.solver.propagate_redundant_roots_for_test();
                assert!(
                    encoder.solver.root_sources_for_test().iter().any(
                        |(literal, artifact, body)| {
                            *literal == !three
                                && *artifact != source_artifact
                                && !artifact.is_local()
                                && canonical_clause(body) == canonical_clause(&source)
                        }
                    ),
                    "the root retains the learned long clause as its source"
                );
                for _ in 0..4 {
                    encoder.solver.reduce();
                }
                assert!(
                    encoder
                        .solver
                        .transient_clause_artifact_for_test(&source)
                        .is_none(),
                    "ordinary reduction deletes the source clause"
                );
                let activation = encoder.solver.certificate.activation_prefix();
                assert!(matches!(
                    encoder.solver.solve(&activation, &mut || false),
                    SolveResult::Sat
                ));
                let graph = &encoder.solver.certificate.structural_capture;
                graph
                    .audit_structure(&first, &control)
                    .expect("released capture still audits");
                let source_link = graph.links().iter().find(|link| {
                    matches!(&link.target, TransientLinkTarget::Clause(body)
                        if canonical_clause(body) == canonical_clause(&source))
                });
                let source_kept = source_link.is_some();
                assert_eq!(
                    source_link.unwrap().artifact,
                    source_artifact,
                    "the pin names the original source artifact, not the composed root"
                );
                let IntroductionRecipe::TrustedLearned { clause, scope } =
                    &graph.introductions()[source_link.unwrap().record]
                else {
                    panic!("the deleted source comes from the accepted learned submission");
                };
                let source_recipe = (clause.clone(), *scope);
                assert!(
                    source_kept,
                    "a live root pins its source in either release mode"
                );
                let truth = encoder.true_lit;
                let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
                (owner, three, source, source_recipe, truth)
            };
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        solver
            .recapture_context(|sink, actual, registry| {
                assert!(sink.recapture_local_context(actual, actual, registry)?);
                Ok(())
            })
            .unwrap();
        let mut census = solver.checked_occurrences(&second).unwrap();
        assert!(
            census.planning_records().any(|(role, emission, _)| {
                matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
                    && canonical_clause(emission.raw()) == canonical_clause(&source)
            }),
            "the second census still requires the deleted source's exact body"
        );
        let plan = ReplayPlan::build(&capture, &census)
            .expect("the supported second-check root consequence has an accepted source");
        let receipts = crate::engine::encode::replay_approval::recapture_records(
            &mut census,
            capture.graph(),
            &plan,
            &second,
            &control,
        )
        .unwrap();
        crate::engine::encode::replay_approval::recapture_approvals(
            &mut census,
            capture.graph(),
            &plan,
            &receipts,
        )
        .unwrap();
        let recaptured = &census.certificate().structural_capture;
        assert!(
            recaptured.introductions().iter().any(|recipe| {
                matches!(recipe, IntroductionRecipe::TrustedLearned { clause, scope }
                if clause == &source_recipe.0 && *scope == source_recipe.1)
            }),
            "check two commits the accepted source recipe even when its association is lost"
        );
        let completion = census.seal_retirement().unwrap();
        let (mut native, activation) = solver
            .retire_after_replay(&second, &control, completion)
            .unwrap();
        native
            .recapture_retired_context(&control, |sink, actual, registry| {
                assert!(sink.recapture_local_context(actual, actual, registry)?);
                Ok(())
            })
            .unwrap();
        native
            .certificate
            .structural_capture
            .audit_structure(&second, &control)
            .unwrap();
        assert!(matches!(
            native.solve(&activation, &mut || false),
            SolveResult::Sat
        ));
        let owner = RetainedEngine::from_solver(native, truth);
        let (third, _) = append_prepared(&mut session, "(check-sat)");
        let (third_capture, mut third_solver) = replay_pair(owner, &third, &control);
        assert!(
            third_capture.graph().introductions().iter().any(|recipe| {
                matches!(recipe, IntroductionRecipe::TrustedLearned { clause, scope }
                if clause == &source_recipe.0 && *scope == source_recipe.1)
            }),
            "the source recipe is still present before the actual third plan"
        );
        let third_census = third_solver.checked_occurrences(&third).unwrap();
        assert!(third_census.planning_records().any(|(role, emission, _)| {
            matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
                && canonical_clause(emission.raw()) == canonical_clause(&source)
        }));
        set_release_disabled(false);
    }
}

// An approved composed root keeps its source link after native source deletion;
// the next real checked census still builds a replay plan from that evidence.
#[test]
fn composed_root_source_link_survives_native_deletion_after_recapture() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use crate::engine::encode::structural_capture::{set_release_disabled, CaptureStorage};
    use crate::engine::sat::retained::CheckedOccurrenceSource;

    const FIRST: &str = concat!(
        "(set-logic QF_UF)",
        "(declare-const p Bool)(declare-const q Bool)",
        "(declare-const u Bool)(declare-const v Bool)",
        "(declare-const x Bool)(declare-const y Bool)(declare-const escape Bool)",
        "(define-fun g1 () Bool (and p (and (or (not p) q) (or (not p) (not q)))))",
        "(define-fun g2 () Bool (and u (and (or (not u) v) (or (not u) (not v)))))",
        "(define-fun g3 () Bool (and x (and (or (not x) y) (or (not x) (not y)))))",
        "(assert (or escape g1 g2 (not g3)))",
        "(assert (or escape (not g1) (not g2) g3))(check-sat)"
    );

    fn gates(snapshot: &QuerySnapshot, dag: &Dag) -> [u32; 3] {
        ["p", "u", "x"].map(|name| {
            (0..dag.len() as u32)
                .find(|&id| {
                    matches!(dag.node(id).operator, Operator::And)
                        && dag.args(id).len() == 2
                        && snapshot
                            .term(dag.node(dag.args(id)[0]).term)
                            .is_some_and(|child| {
                                matches!(child.operator, Operator::Apply(d)
                                    if snapshot.declaration(d).unwrap().name == name)
                            })
                })
                .expect("contradictory conjunction remains encoded")
        })
    }

    let (_session, snapshot, control) = prepared_script(FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let gate_ids = gates(&snapshot, &dag);
    for case in 0..3 {
        let mut encoder = checked_producer_with_retention::<()>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        let [one, two, three] = gate_ids.map(|id| encoder.lit(id));
        let assumptions = match case {
            0 => vec![one],
            1 => vec![two],
            _ => vec![!one, !two, three],
        };
        assert!(
            matches!(
                encoder.solver.solve(&assumptions, &mut || false),
                SolveResult::Unsat
            ),
            "the injected redundant clauses follow from local definitions, case={case}"
        );
    }

    let mut failures = Vec::new();
    for disabled in [true, false] {
        set_release_disabled(disabled);
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let (owner, three, source, source_kept, source_recipe, truth) =
            {
                let mut encoder =
                    checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
                encoder.encode(&control).unwrap();
                encoder.bind_certificate_nodes();
                let [one, two, three] = gates(&first, &dag).map(|id| encoder.lit(id));
                let source = [!three, one, two];
                let named_source = encoder
                    .solver
                    .admit_artifact(
                        &first,
                        crate::engine::artifact::ArtifactMeta::new(
                            crate::engine::artifact::PassDiscipline::Local,
                            crate::engine::artifact::ProvenanceSet::for_snapshot(
                                [first.assertions()[0].id],
                                &first,
                            )
                            .unwrap(),
                            crate::engine::artifact::ValidityContext::Local,
                        )
                        .unwrap(),
                    )
                    .unwrap();
                let source_artifact = named_source;
                for body in [
                    source,
                    [!three, !one, two],
                    [!three, one, !two],
                    [!three, !one, !two],
                ] {
                    encoder
                        .solver
                        .admit_redundant_with_artifact_for_test(&body, source_artifact)
                        .unwrap();
                }
                let named = encoder
                    .solver
                    .admit_artifact(
                        &first,
                        crate::engine::artifact::ArtifactMeta::new(
                            crate::engine::artifact::PassDiscipline::Local,
                            crate::engine::artifact::ProvenanceSet::for_snapshot(
                                [first.assertions()[1].id],
                                &first,
                            )
                            .unwrap(),
                            crate::engine::artifact::ValidityContext::Local,
                        )
                        .unwrap(),
                    )
                    .unwrap();
                for literal in [!one, !two] {
                    encoder
                        .solver
                        .admit_redundant_with_artifact_for_test(&[literal], named)
                        .unwrap();
                }
                encoder.solver.propagate_redundant_roots_for_test();
                assert!(
                    encoder.solver.root_sources_for_test().iter().any(
                        |(literal, artifact, body)| {
                            *literal == !three
                                && !artifact.is_local()
                                && canonical_clause(body) == canonical_clause(&source)
                        }
                    ),
                    "the root retains the learned long clause as its source"
                );
                encoder.solver.freeze_var(three.var());
                assert!(
                    encoder
                        .solver
                        .transient_clause_artifact_for_test(&source)
                        .is_some(),
                    "the physical source is retained through second recapture"
                );
                let activation = encoder.solver.certificate.activation_prefix();
                assert!(matches!(
                    encoder.solver.solve(&activation, &mut || false),
                    SolveResult::Sat
                ));
                let graph = &encoder.solver.certificate.structural_capture;
                graph
                    .audit_structure(&first, &control)
                    .expect("released capture still audits");
                let source_link = graph.links().iter().find(|link| {
                    matches!(&link.target, TransientLinkTarget::Clause(body)
                        if canonical_clause(body) == canonical_clause(&source))
                });
                let source_kept = source_link.is_some();
                let IntroductionRecipe::TrustedLearned { clause, scope } =
                    &graph.introductions()[source_link.unwrap().record]
                else {
                    panic!("the deleted source comes from the accepted learned submission");
                };
                let source_recipe = (clause.clone(), *scope);
                assert!(
                    source_kept,
                    "a live root pins its source in either release mode"
                );
                let truth = encoder.true_lit;
                let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
                (owner, three, source, source_kept, source_recipe, truth)
            };
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        solver
            .recapture_context(|sink, actual, registry| {
                assert!(sink.recapture_local_context(actual, actual, registry)?);
                Ok(())
            })
            .unwrap();
        let mut census = solver.checked_occurrences(&second).unwrap();
        assert!(
            census.planning_records().any(|(role, emission, _)| {
                matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
                    && canonical_clause(emission.raw()) == canonical_clause(&source)
            }),
            "the second census still requires the deleted source's exact body"
        );
        let (_, _, _, view) = census.planning_context();
        for (role, emission, admin) in census.planning_records() {
            if !admin
                && matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
            {
                let rr =
                    crate::engine::encode::replay_plan::NeededRecords::resolve_sequence_for_test(
                        capture.graph(),
                        &second,
                        &control,
                        &[(role, emission)],
                        view,
                    )
                    .unwrap();
                eprintln!(
                    "specific root artifact={:?} raw={:?} resolve={:?}",
                    emission.artifact(),
                    emission.raw(),
                    rr
                );
            }
        }
        let plan = ReplayPlan::build(&capture, &census);
        eprintln!(
            "root source release_disabled={disabled} kept={source_kept} plan={:?}",
            plan.as_ref().err()
        );
        if let Err(error) = plan {
            failures.push((disabled, false, format!("second check {error:?}")));
            set_release_disabled(false);
            continue;
        }
        let plan = plan.unwrap();
        let receipts = crate::engine::encode::replay_approval::recapture_records(
            &mut census,
            capture.graph(),
            &plan,
            &second,
            &control,
        )
        .unwrap();
        crate::engine::encode::replay_approval::recapture_approvals(
            &mut census,
            capture.graph(),
            &plan,
            &receipts,
        )
        .unwrap();
        let recaptured = &census.certificate().structural_capture;
        assert!(
            recaptured.introductions().iter().any(|recipe| {
                matches!(recipe, IntroductionRecipe::TrustedLearned { clause, scope }
                if clause == &source_recipe.0 && *scope == source_recipe.1)
            }),
            "check two commits the accepted source recipe even when its association is lost"
        );
        eprintln!(
            "composed recap disabled={disabled} recipe_alive=true links={:?}",
            recaptured.links()
        );
        let completion = census.seal_retirement().unwrap();
        let (mut native, activation) = solver
            .retire_after_replay(&second, &control, completion)
            .unwrap();
        native
            .recapture_retired_context(&control, |sink, actual, registry| {
                assert!(sink.recapture_local_context(actual, actual, registry)?);
                Ok(())
            })
            .unwrap();
        native
            .certificate
            .structural_capture
            .audit_structure(&second, &control)
            .unwrap();
        assert!(matches!(
            native.solve(&activation, &mut || false),
            SolveResult::Sat
        ));
        assert!(
            native.transient_clause_artifact_for_test(&source).is_some(),
            "the exact source physical store survives native second SAT"
        );
        assert!(native.delete_one_matching_long_for_test(&source));
        assert!(native.transient_clause_artifact_for_test(&source).is_none());
        eprintln!(
            "late native source deletion disabled={disabled} links={:?}",
            native.certificate.structural_capture.links()
        );
        let owner = RetainedEngine::from_solver(native, truth);
        let (third, _) = append_prepared(&mut session, "(check-sat)");
        let (third_capture, mut third_solver) = replay_pair(owner, &third, &control);
        assert!(
            third_capture.graph().introductions().iter().any(|recipe| {
                matches!(recipe, IntroductionRecipe::TrustedLearned { clause, scope }
                if clause == &source_recipe.0 && *scope == source_recipe.1)
            }),
            "the source recipe is still present before the actual third plan"
        );
        let third_census = third_solver.checked_occurrences(&third).unwrap();
        assert!(third_census.planning_records().any(|(role, emission, _)| {
            matches!(role, CheckedOccurrenceSource::Reason { literal, .. } if literal == !three)
                && canonical_clause(emission.raw()) == canonical_clause(&source)
        }));
        let third_plan = ReplayPlan::build(&third_capture, &third_census);
        eprintln!(
            "actual third composed plan disabled={disabled} recipe_alive=true error={:?}",
            third_plan.as_ref().err()
        );
        if let Err(error) = third_plan {
            failures.push((disabled, true, format!("{error:?}")));
        }
        set_release_disabled(false);
    }
    assert!(
        failures.is_empty(),
        "a live composed root still consumes its natively deleted source: {failures:?}"
    );
}

#[derive(Default)]
struct ObservedPendingCapture {
    graph: StructuralCapture,
    window: usize,
    window_handles: Vec<AcceptedStepId>,
    stores: Vec<(usize, usize, usize)>,
}

struct ObservedPendingRetention;

impl structural_capture::CapturePolicy for ObservedPendingRetention {
    const RETAIN: bool = true;
    type Source<'a> = &'a QuerySnapshot;
    type Storage = ObservedPendingCapture;

    fn source(snapshot: &QuerySnapshot) -> Self::Source<'_> {
        snapshot
    }

    fn prepare(
        storage: &Self::Storage,
        source: &Self::Source<'_>,
        rule: &CertificateRule,
    ) -> Result<Option<IntroductionRecipe>, crate::engine::retained::ReplayIncompatibility> {
        RetainedTables::prepare(&storage.graph, source, rule)
    }
}

impl structural_capture::CaptureStorage for ObservedPendingCapture {
    fn enable_observation(&mut self) {
        self.graph.enable_observation();
    }
    fn mutation_epoch(&self) -> u64 {
        self.graph.mutation_epoch()
    }
    fn record_storage_mutation(&mut self) {
        self.graph.record_storage_mutation();
    }
    fn has_transient_store(&self, body: &[Lit], artifact: ArtifactId) -> bool {
        self.graph.has_transient_store(body, artifact)
    }
    fn record_search_terminal(&mut self, event: sat::certificate::SearchTerminal) {
        self.graph.record_search_terminal(event);
    }
    fn search_terminal(&self) -> Option<&sat::certificate::SearchTerminal> {
        self.graph.search_terminal()
    }
    fn record(
        &mut self,
        rule: &CertificateRule,
        handle: AcceptedStepId,
        recipe: IntroductionRecipe,
        binding: &crate::certify::CheckBinding,
        disposition: structural_capture::SubmissionDisposition,
    ) {
        if matches!(
            &disposition,
            structural_capture::SubmissionDisposition::Search(_)
        ) {
            self.window += 1;
            self.window_handles.push(handle);
        }
        self.graph
            .record(rule, handle, recipe, binding, disposition);
    }
    fn reject(&mut self, reason: crate::engine::retained::ReplayIncompatibility) {
        self.graph.reject(reason);
    }
    fn failure(&self) -> Option<crate::engine::retained::ReplayIncompatibility> {
        self.graph.failure()
    }
    fn record_metadata(
        &mut self,
        handle: AcceptedStepId,
        metadata: &ArtifactMeta,
    ) -> Result<(), crate::engine::retained::ReplayIncompatibility> {
        self.graph.record_metadata(handle, metadata)
    }
    fn record_clause(
        &mut self,
        handle: AcceptedClauseId,
        source: ClauseSource,
        artifact: ArtifactId,
    ) -> Result<(), crate::engine::retained::ReplayIncompatibility> {
        self.graph.record_clause(handle, source, artifact)
    }
    fn clear_transient_pending(&mut self) {
        self.graph.clear_transient_pending();
    }
    fn promote_transient(&mut self) {
        self.graph.promote_transient();
    }
    fn transient_clause_deleted(&mut self, body: &[Lit], artifact: ArtifactId) {
        self.graph.transient_clause_deleted(body, artifact);
    }
    fn root_source_recorded(&mut self, literal: Lit, body: &[Lit], artifact: ArtifactId) {
        self.graph.root_source_recorded(literal, body, artifact);
    }
    fn root_source_retired(&mut self, literal: Lit) {
        self.graph.root_source_retired(literal);
    }
    fn store_transient_link(
        &mut self,
        store: sat::certificate::TransientStore,
        artifact: ArtifactId,
        registry: &crate::engine::artifact::ArtifactRegistry,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), structural_capture::TransientLinkError> {
        let body = match &store {
            sat::certificate::TransientStore::Clause(body) => body.as_ref(),
            sat::certificate::TransientStore::RootUnit { clause, .. } => clause.as_ref(),
        };
        let unmatched = self
            .graph
            .pending_links()
            .iter()
            .filter(|entry| {
                self.window_handles.contains(&entry.handle)
                    && entry
                        .raw
                        .as_deref()
                        .is_none_or(|raw| canonical_clause(raw) != canonical_clause(body))
            })
            .count();
        self.graph
            .store_transient_link(store, artifact, registry, poll)?;
        self.stores
            .push((self.window, unmatched, self.graph.pending_links().len()));
        self.window = 0;
        self.window_handles.clear();
        Ok(())
    }
    fn capture_artifact(
        &mut self,
        artifact: ArtifactId,
        registry: &crate::engine::artifact::ArtifactRegistry,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(), crate::engine::artifact::ArtifactInspectionError> {
        self.graph.capture_artifact(artifact, registry, poll)
    }
    fn record_normalization(&mut self, event: sat::certificate::RootNormalization) {
        self.graph.record_normalization(event);
    }
    fn record_local_context(&mut self, artifact: ArtifactId) {
        self.graph.record_local_context(artifact);
    }
    fn audit_structure(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<(), crate::engine::retained::RetainedPreparationError> {
        self.graph.audit_structure(snapshot, control)
    }
    fn graph(&self) -> Option<&StructuralCapture> {
        Some(&self.graph)
    }
    fn seal(&mut self) -> Option<StructuralCapture> {
        self.graph.seal()
    }
    fn introductions(&self) -> &[IntroductionRecipe] {
        self.graph.introductions()
    }
}

#[test]
fn search_stores_bound_pending_submissions_to_the_current_window() {
    use structural_capture::CaptureStorage;
    let mut script = String::from("(set-logic QF_UF)(declare-sort U 0)");
    for index in 0..4 {
        script.push_str(&format!("(declare-fun f{index} (Bool) U)(declare-const p{index} Bool)(declare-const q{index} Bool)(assert (distinct (f{index} true) (f{index} false)))(assert (= (f{index} p{index}) (f{index} q{index})))"));
    }
    script.push_str("(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder =
        checked_producer_with_retention::<ObservedPendingRetention>(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let initial = encoder
        .solver
        .certificate
        .structural_capture
        .graph
        .pending_links()
        .len();
    {
        let capture = &mut encoder.solver.certificate.structural_capture;
        capture.stores.clear();
        capture.window = initial;
        capture.window_handles = capture
            .graph
            .pending_links()
            .iter()
            .map(|entry| entry.handle)
            .collect();
    }
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), false);
    }
    for index in 0..4 {
        let name = format!("p{index}");
        let node = (0..dag.len() as u32).find(|&id| matches!(dag.node(id).operator, Operator::Apply(declaration) if snapshot.declaration(declaration).unwrap().name == name)).unwrap();
        let literal = encoder.lit(node);
        encoder
            .solver
            .set_phase(literal.var(), !literal.is_negated());
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.stats().theory_conflicts > 0);
    assert!(!encoder.solver.certificate.failed());
    let capture = &encoder.solver.certificate.structural_capture;
    assert!(capture.failure().is_none());
    let windows: Vec<_> = capture
        .stores
        .iter()
        .filter(|(_, unmatched, _)| *unmatched > 0)
        .collect();
    eprintln!(
        "initial queued={initial}; store windows={:?}",
        capture.stores
    );
    assert!(
        windows.len() >= 3,
        "three stores must discard unmatched search submissions"
    );
    for &(submissions, _, pending) in &capture.stores {
        assert!(pending <= submissions, "the store retains only its current window: pending={pending}, submissions={submissions}");
        assert!(
            pending <= initial + 5,
            "search-time pending stays below the queued-atom bound"
        );
    }
}
