// Behavioural tests for the captured-graph audit: each family builds a real capture from
// the real producers and the real checking certificate, then asserts the audit passes on
// the finished graph (a post-capture walk, so it must accept every committed record).
use super::*;
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::certificate::AttachmentSink;

type AudSink<'a> =
    CheckingCertificate<'a, sat::certificate::NoLrat, crate::engine::retained::RetainedTables>;

fn audit_ok<'a>(sink: &AudSink<'a>, snapshot: &QuerySnapshot, control: &CheckControl) {
    if let Err(error) = sink.audit_structural_capture(snapshot, control) {
        panic!("audit passes on a real capture: {:?}", error);
    }
}

// ---- the seven passing families --------------------------------------------

#[test]
fn audit_roots_and_normalization_pass_real_capture() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert true)(assert (and p (or p q)))(assert p)(assert p)(check-sat-assuming (q))",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        audit_ok(&encoder.solver.certificate, &snapshot, &control);
    }
}

#[test]
fn audit_scopes_and_definitions_pass_real_capture() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat-assuming ((not q)))");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let assertion = encoder
        .solver
        .artifact_metadata(encoder.assertion_artifacts[0])
        .unwrap();
    let assumption = dag.assumption_metadata(0);
    let metadata = assertion.compose(assumption).unwrap();
    let original = TermRef::Original(snapshot.assertions()[0].term);
    let physical = encoder
        .solver
        .certificate
        .sat_terms
        .iter()
        .enumerate()
        .find_map(|(v, t)| (*t == Some((original, true))).then_some(Var(v as u32).pos()))
        .unwrap();
    let direction = DefinitionDirection::Both;
    let sink = &mut encoder.solver.certificate;
    let term = sink
        .fresh_boolean(
            &snapshot,
            FreshBoolean {
                operator: Operator::Not,
                arguments: Box::new([original]),
            },
        )
        .unwrap();
    assert!(sink.default_definition(
        &snapshot,
        DefaultDefinition {
            term,
            lit: !physical,
            auxiliaries: &[],
            direction,
            clauses: &mut Vec::new()
        },
        &metadata
    ));
    audit_ok(&encoder.solver.certificate, &snapshot, &control);
}

#[test]
fn audit_ite_and_implied_equality_pass_real_capture() {
    for script in [
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.assert_implied_equalities().unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        audit_ok(&encoder.solver.certificate, &snapshot, &control);
    }
}

#[test]
fn audit_proxy_pass_real_capture() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    audit_ok(&encoder.solver.certificate, &snapshot, &control);
}

#[test]
fn audit_symmetry_pass_real_capture() {
    for &(_, body, _) in cases::SYMMETRY_CASES {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        encoder.encode(&control).unwrap();
        assert!(encoder.assert_symmetry_breaking() > 0);
        assert!(encoder.solver.certificate.ready_for_search());
        audit_ok(&encoder.solver.certificate, &snapshot, &control);
    }
}

#[test]
fn audit_ordered_euf_pass_real_capture() {
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))",
        "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot, &control, &dag);
        let (answer, sink) =
            solve_with_encoder(&snapshot, &control, &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        audit_ok(&sink, &snapshot, &control);
    }
}

#[test]
fn audit_normalization_pass_real_capture() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(
        !encoder
            .solver
            .certificate
            .structural_capture
            .normalizations()
            .is_empty(),
        "real root normalizations captured"
    );
    audit_ok(&encoder.solver.certificate, &snapshot, &control);
}

// ---- ownership (R1): the same session passes a later check; another is alien ----

fn reason(error: &RetainedPreparationError) -> &ReplayIncompatibility {
    match error {
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason)) => reason,
        other => panic!("expected a checked-replay rejection, got {other:?}"),
    }
}

#[test]
fn audit_passes_at_a_later_check_of_the_same_session() {
    // Variant 1: the later check asserts one more formula.
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (or p q)))(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &first, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let (later, control) = append_prepared(&mut session, "(assert (or p q))(check-sat)");
    assert_eq!(
        Ok(()),
        encoder
            .solver
            .certificate
            .audit_structural_capture(&later, &control),
        "audit passes at a later check (new assertion) of the same session"
    );

    // Variant 2: the later check uses different assumptions.
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat-assuming (q))",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &first, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let (later, control) = append_prepared(&mut session, "(check-sat-assuming ((not q)))");
    assert_eq!(
        Ok(()),
        encoder
            .solver
            .certificate
            .audit_structural_capture(&later, &control),
        "audit passes at a later check (different assumptions) of the same session"
    );

    // Variant 3: the later check pushes, asserts, and pops.
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &first, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let (later, control) = append_prepared(&mut session, "(push 1)(assert q)(pop 1)(check-sat)");
    assert_eq!(
        Ok(()),
        encoder
            .solver
            .certificate
            .audit_structural_capture(&later, &control),
        "audit passes at a later check (push, assert, pop) of the same session"
    );
}

#[test]
fn audit_learned_clause_pass_real_capture() {
    let mut saw_learned = false;
    super::structural_witness_tests::with_stored_learned_capture(|snapshot, control, sink| {
        saw_learned |= sink.structural_capture.introductions().iter().any(|record|
            matches!(record, IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty()));
        audit_ok(sink, snapshot, control);
    });
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot, &control, &dag);
        let (answer, sink) =
            solve_with_encoder(&snapshot, &control, &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        saw_learned |= sink
            .structural_capture
            .introductions()
            .iter()
            .any(|record| {
                matches!(record, IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty())
            });
        audit_ok(&sink, &snapshot, &control);
    }
    assert!(saw_learned, "search learned a clause");
}

#[test]
fn audit_rejects_a_graph_of_another_session() {
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (or p q)))(assert p)(check-sat)";
    let (_session_a, snapshot_a, control_a) = prepared_script(script);
    let dag = Dag::build(&snapshot_a, &control_a).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot_a,
        &control_a,
        &dag,
    );
    encoder.encode(&control_a).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());

    let (_session_b, snapshot_b, control_b) = prepared_script(script);
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot_b, &control_b)
        .expect_err("audit of session A's graph against session B's snapshot is alien");
    assert_eq!(
        &ReplayIncompatibility::AlienRecipe,
        reason(&error),
        "another session is alien"
    );
}

#[test]
fn damage_binding_foreign_session_is_alien() {
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (or p q)))(assert p)(check-sat)";
    let (_session_a, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());

    // Another session of the same script text: the foreign binding differs from the
    // check's only in its session, while the same terms still resolve, so the damage
    // is observable only in the binding.
    let (_session_b, snapshot_b, control_b) = prepared_script(script);
    let dag_b = Dag::build(&snapshot_b, &control_b).unwrap();
    let mut foreign = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot_b,
        &control_b,
        &dag_b,
    );
    foreign.encode(&control_b).unwrap();
    assert!(foreign.solver.certificate.ready_for_search());
    audit_ok(&foreign.solver.certificate, &snapshot_b, &control_b);
    let binding = foreign
        .solver
        .certificate
        .structural_capture
        .binding()
        .clone();
    assert_ne!(
        encoder
            .solver
            .certificate
            .structural_capture
            .binding()
            .session(),
        binding.session(),
        "same-script foreign bindings differ in session"
    );
    audit_ok(&encoder.solver.certificate, &snapshot, &control);
    encoder
        .solver
        .certificate
        .structural_capture
        .set_capture_binding_for_test(binding);
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the swapped-in foreign binding is alien");
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- damage tests: one committed record is damaged; the exact reason is asserted ----

use super::structural_capture::{
    CapturedTerm, IntroductionRecipe, PendingTransient, StructuralCapture,
};

fn find_record<F>(capture: &StructuralCapture, pred: F) -> usize
where
    F: Fn(&IntroductionRecipe) -> bool,
{
    capture
        .introductions()
        .iter()
        .position(&pred)
        .expect("a record of the damaged kind exists")
}

fn audit_damaged<F>(script: &str, damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        encoder
            .solver
            .certificate
            .audit_structural_capture(&snapshot, &control)
            .is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    damage(&mut encoder.solver.certificate.structural_capture, records);
    encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

const DAMAGE_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (or p q)))(assert p)(check-sat)";

#[test]
fn damage_scope_out_of_range_is_missing() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Definition { .. })
        });
        capture.set_scope_to(index, len);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_clause_record_out_of_range_is_missing() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, len| {
        capture.set_clause_record_to(0, len);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_scope_pointed_at_self_is_cyclic() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, _len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Definition { .. })
        });
        capture.set_scope_to(index, index);
    });
    assert_eq!(&ReplayIncompatibility::CyclicRecipe, reason(&error));
}

#[test]
fn damage_scope_pointed_at_a_later_record_is_cyclic() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Definition { .. })
        });
        capture.set_scope_to(index, len - 1);
    });
    assert_eq!(&ReplayIncompatibility::CyclicRecipe, reason(&error));
}

#[test]
fn damage_clause_ordinal_beyond_its_record_is_invalid() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, _len| {
        capture.set_clause_ordinal_to(0, u32::MAX);
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_metadata_on_a_kind_that_carries_none_is_invalid() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, _len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Term { .. })
        });
        capture.retarget_metadata_to(index);
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_metadata_record_out_of_range_is_missing() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, len| {
        capture.retarget_metadata_to(len);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_original_term_foreign_is_alien() {
    let (_session_a, snapshot_a, control_a) = prepared_script(DAMAGE_SCRIPT);
    let (_session_b, snapshot_b, _control_b) =
        prepared_script("(set-logic QF_UF)(declare-const x Bool)(assert x)(check-sat)");
    let foreign = snapshot_b
        .ir_id(snapshot_b.assertions()[0].term)
        .expect("session B holds an original term");
    let dag = Dag::build(&snapshot_a, &control_a).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot_a,
        &control_a,
        &dag,
    );
    encoder.encode(&control_a).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    audit_ok(&encoder.solver.certificate, &snapshot_a, &control_a);
    let index = find_record(&encoder.solver.certificate.structural_capture, |recipe| {
        matches!(recipe, IntroductionRecipe::Definition { .. })
    });
    encoder
        .solver
        .certificate
        .structural_capture
        .set_definition_term_to(index, CapturedTerm::Original(foreign));
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot_a, &control_a)
        .expect_err("a foreign original term is alien");
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_final_premise_not_single_empty_is_invalid() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (_answer, mut certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    audit_ok(&certificate, &snapshot, &control);
    let final_index = find_record(&certificate.structural_capture, |recipe| {
        matches!(recipe, IntroductionRecipe::Final { .. })
    });
    let other = find_record(&certificate.structural_capture, |recipe| {
        matches!(recipe, IntroductionRecipe::Root { .. })
    });
    certificate
        .structural_capture
        .set_premise_to(final_index, other);
    let error = certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("a Final premise that is not the single empty clause is invalid");
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_removed_owned_artifact_is_missing() {
    let error = audit_damaged(DAMAGE_SCRIPT, |capture, _len| {
        let artifact = capture.clauses()[0].artifact;
        let index = capture
            .artifacts()
            .iter()
            .position(|owned| owned.id == artifact)
            .expect("the first clause's artifact is owned");
        capture.remove_artifact(index);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_clause_artifact_unowned_is_missing() {
    let unowned = crate::engine::artifact::ArtifactId::unowned_for_test();
    let error = audit_damaged(NORM_OWNED_SCRIPT, |capture, _len| {
        assert!(!capture.artifacts().iter().any(|owned| owned.id == unowned));
        let index = capture
            .clauses()
            .iter()
            .position(|clause| {
                !clause.artifact.is_local()
                    && capture
                        .artifacts()
                        .iter()
                        .any(|owned| owned.id == clause.artifact)
            })
            .expect("a clause with an owned artifact");
        capture.set_clause_artifact_to(index, unowned);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn audit_stopped_control_aborts_not_rejects() {
    let (_session, snapshot, control) = prepared_script(DAMAGE_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("a stopped control aborts the audit");
    match error {
        RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)) => {}
        other => panic!("expected Aborted(Stopped), got {other:?}"),
    }
}

#[test]
fn audit_control_that_stops_on_the_nth_poll_reports_that_stop() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (_session, snapshot, control) = prepared_script(DAMAGE_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let ticks = Rc::new(Cell::new(0));
    let stopped = Rc::clone(&ticks);
    let control = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..crate::query::CheckLimits::default()
        },
        move || {
            let n = stopped.get() + 1;
            stopped.set(n);
            if n >= 3 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("a control that stops on the third poll aborts the audit");
    match error {
        RetainedPreparationError::Aborted(RetainedAbort::Stopped(
            crate::check_control::StopReason::TimedOut,
        )) => {}
        other => panic!("expected Aborted(Stopped(TimedOut)), got {other:?}"),
    }
    assert_eq!(
        ticks.get(),
        3,
        "the audit stopped on the third poll, mid-walk"
    );
}

// ---- round-3 damage tests on real captures ----------------------------------

const SYMMETRY_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))(check-sat)";

fn audit_damaged_symmetry<F>(damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize),
{
    let (_session, snapshot, control) = prepared_script(SYMMETRY_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        encoder
            .solver
            .certificate
            .audit_structural_capture(&snapshot, &control)
            .is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    damage(&mut encoder.solver.certificate.structural_capture, records);
    encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

#[cfg(any(feature = "certify", feature = "proofs"))]
fn audit_damaged_with<F>(script: &str, damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize, &QuerySnapshot),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        encoder
            .solver
            .certificate
            .audit_structural_capture(&snapshot, &control)
            .is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    damage(
        &mut encoder.solver.certificate.structural_capture,
        records,
        &snapshot,
    );
    encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

#[test]
fn damage_conjunct_premise_out_of_range_is_missing() {
    let error = audit_damaged_symmetry(|capture, len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Conjunct { .. })
        });
        capture.set_premise_to(index, len);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_conjunct_premise_pointed_at_self_is_cyclic() {
    let error = audit_damaged_symmetry(|capture, _len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Conjunct { .. })
        });
        capture.set_premise_to(index, index);
    });
    assert_eq!(&ReplayIncompatibility::CyclicRecipe, reason(&error));
}

#[test]
fn damage_conjunct_premise_wrong_kind_is_invalid() {
    let error = audit_damaged_symmetry(|capture, _len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Conjunct { .. })
        });
        capture.set_premise_to(index, 0); // record 0 is a Scope, never an OriginalRoot or Conjunct
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_orbit_range_premise_wrong_kind_is_invalid() {
    let error = audit_damaged_symmetry(|capture, _len| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        capture.set_orbit_range_premise_to(index, 0); // record 0 is a Scope
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_artifact_ancestry_foreign_owner_is_alien() {
    let error = audit_damaged_with(DAMAGE_SCRIPT, |capture, _len, snapshot| {
        capture.set_artifact_ancestry_owner_for_test(0, snapshot.owner() ^ u64::MAX);
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_artifact_ancestry_cyclic_is_cyclic() {
    let error = audit_damaged_with(DAMAGE_SCRIPT, |capture, _len, _snapshot| {
        capture.cyclicize_artifact_ancestry_for_test(0);
    });
    assert_eq!(&ReplayIncompatibility::CyclicRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_normalization_reason_only_artifact_removed_is_missing() {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (or (not p) q))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate = RetainedCheckingCertificate::with_level(
        &snapshot,
        crate::certify::UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|c| panic!("first-check certificate: {:?}", c.failure));
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let first = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    let true_var = encoder.true_lit.var();
    let roots: Vec<_> = first
        .normalizations()
        .iter()
        .filter(|e| e.source.iter().all(|lit| lit.var() != true_var))
        .collect();
    let unit = roots
        .iter()
        .find(|e| e.reasons.is_empty())
        .expect("the unit root normalizes with no reasons");
    let reason_artifact = unit.source_artifact;
    let unit_lit = unit.source[0];
    let metadata = crate::engine::artifact::ArtifactMeta::new(
        crate::engine::artifact::PassDiscipline::Local,
        crate::engine::artifact::ProvenanceSet::for_local_scaffolding(&snapshot),
        crate::engine::artifact::ValidityContext::Local,
    )
    .expect("local scaffolding metadata");
    let new_root = encoder
        .solver
        .admit_artifact(&snapshot, metadata)
        .expect("root artifact admitted");
    assert!(encoder
        .solver
        .add_clause_with_artifact(std::slice::from_ref(&unit_lit), new_root)
        .expect("already-true root re-admitted"));
    let capture = &encoder.solver.certificate.structural_capture;
    let [ev] = capture.normalizations() else {
        panic!("re-added root records exactly one normalization");
    };
    assert_eq!(ev.source_artifact, new_root);
    assert!(matches!(
        ev.outcome,
        RootNormalizationOutcome::Satisfied(lit) if lit == unit_lit
    ));
    assert_eq!(ev.reasons.as_ref(), [(!unit_lit, reason_artifact)]);
    // reason_artifact is named only as this normalization's reason, so its removal is
    // rejected solely by the normalization reason check.
    assert!(!capture
        .clauses()
        .iter()
        .any(|c| c.artifact == reason_artifact));
    audit_ok(&encoder.solver.certificate, &snapshot, &control);
    encoder
        .solver
        .certificate
        .structural_capture
        .remove_owned_artifact_by_id(reason_artifact);
    let error = encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the reason-only artifact's removal is rejected");
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
const NORM_OWNED_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert (or (not p) q))(assert (or (not q) r))(assert r)(check-sat)";

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_normalization_source_unowned_is_missing() {
    let unowned = crate::engine::artifact::ArtifactId::unowned_for_test();
    let error = audit_damaged(NORM_OWNED_SCRIPT, |capture, _len| {
        assert!(!capture.artifacts().iter().any(|owned| owned.id == unowned));
        let index = capture
            .normalizations()
            .iter()
            .position(|event| {
                !event.source_artifact.is_local()
                    && capture
                        .artifacts()
                        .iter()
                        .any(|owned| owned.id == event.source_artifact)
            })
            .expect("a captured event's source artifact is owned");
        capture.set_normalization_source_artifact_for_test(index, unowned);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_normalization_simplified_unowned_is_missing() {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let unowned = crate::engine::artifact::ArtifactId::unowned_for_test();
    let error = audit_damaged(NORM_OWNED_SCRIPT, |capture, _len| {
        assert!(!capture.artifacts().iter().any(|owned| owned.id == unowned));
        let index = capture
            .normalizations()
            .iter()
            .position(|event| {
                matches!(&event.outcome, RootNormalizationOutcome::Simplified(id)
                    if !id.is_local() && capture.artifacts().iter().any(|owned| owned.id == *id))
            })
            .expect("a captured event simplifies to an owned artifact");
        capture.set_normalization_simplified_result_for_test(index, unowned);
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
type FullRetainedCertificate<'a> = CheckingCertificate<
    'a,
    crate::engine::sat::certificate::ProofIds,
    crate::engine::retained::RetainedTables,
>;
#[cfg(any(feature = "certify", feature = "proofs"))]
const NORM_DELETE_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert p)(assert (or p q))(assert (or r q))(assert s)(assert (not s))(check-sat)";

#[cfg(any(feature = "certify", feature = "proofs"))]
fn audit_delete_capture<F>(script: &str, f: F)
where
    F: FnOnce(&QuerySnapshot, &CheckControl, &mut FullRetainedCertificate<'_>),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate =
        FullRetainedCertificate::with_level(&snapshot, crate::certify::UnsatEvidenceLevel::Full);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|c| panic!("{:?}", c.failure));
    let mut stats = EngineStats::default();
    let (_answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut std::time::Instant::now(),
    );
    f(&snapshot, &control, &mut sink);
}

#[cfg(any(feature = "certify", feature = "proofs"))]
fn pigeonhole_script(boxes: usize, holes: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)");
    for i in 0..boxes {
        for j in 0..holes {
            script.push_str(&format!("(declare-const x{i}y{j} Bool)"));
        }
    }
    for i in 0..boxes {
        script.push_str("(assert (or");
        for j in 0..holes {
            script.push_str(&format!(" x{i}y{j}"));
        }
        script.push_str("))");
    }
    for j in 0..holes {
        for a in 0..boxes {
            for b in (a + 1)..boxes {
                script.push_str(&format!("(assert (or (not x{a}y{j}) (not x{b}y{j})))"));
            }
        }
    }
    script.push_str("(check-sat)");
    script
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn audit_delete_normalization_pass_real_capture() {
    audit_delete_capture(NORM_DELETE_SCRIPT, |snapshot, control, sink| {
        assert!(
            sink.structural_capture
                .introductions()
                .iter()
                .any(|r| matches!(r, IntroductionRecipe::Delete { .. })),
            "the capture holds a Delete record"
        );
        // the committed records are internally consistent, so the audit passes
        sink.audit_structural_capture(snapshot, control)
            .expect("the committed Delete capture is consistent");
    });
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn audit_delete_reduction_pass_real_capture() {
    let script = pigeonhole_script(8, 7);
    audit_delete_capture(&script, |snapshot, control, sink| {
        assert!(
            sink.structural_capture
                .introductions()
                .iter()
                .any(|r| matches!(r, IntroductionRecipe::Delete { .. })),
            "the capture holds a Delete record"
        );
        sink.audit_structural_capture(snapshot, control)
            .expect("the committed Delete capture is consistent");
    });
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_delete_clause_out_of_range_is_missing() {
    audit_delete_capture(NORM_DELETE_SCRIPT, |snapshot, control, sink| {
        assert!(
            sink.audit_structural_capture(snapshot, control).is_ok(),
            "the undamaged capture passes the audit"
        );
        let capture = &mut sink.structural_capture;
        let delete = find_record(capture, |r| matches!(r, IntroductionRecipe::Delete { .. }));
        let len = capture.introductions().len();
        capture.set_delete_clause_record_to(delete, 0, len); // a clause beyond the last record
        let error = sink
            .audit_structural_capture(snapshot, control)
            .expect_err("the out-of-range Delete clause is rejected");
        assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
    });
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_delete_clause_pointed_forward_is_cyclic() {
    audit_delete_capture(NORM_DELETE_SCRIPT, |snapshot, control, sink| {
        assert!(
            sink.audit_structural_capture(snapshot, control).is_ok(),
            "the undamaged capture passes the audit"
        );
        let capture = &mut sink.structural_capture;
        let len = capture.introductions().len();
        // a Delete that is not the last record, so index+1 is a valid later record
        let delete = capture
            .introductions()
            .iter()
            .enumerate()
            .filter(|(i, r)| matches!(r, IntroductionRecipe::Delete { .. }) && *i + 1 < len)
            .map(|(i, _)| i)
            .next()
            .expect("a Delete with a later record");
        capture.set_delete_clause_record_to(delete, 0, delete + 1);
        let error = sink
            .audit_structural_capture(snapshot, control)
            .expect_err("the forward-pointing Delete clause is rejected");
        assert_eq!(&ReplayIncompatibility::CyclicRecipe, reason(&error));
    });
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn retained_detach_rejects_and_revokes_on_a_damaged_capture() {
    use super::super::sat::transport::RetainedTransportError;
    use crate::engine::retained::{DisposalProbe, RetainedPreparationError, ReuseRejection};
    let (mut session, snapshot, control) = prepared_script(super::LOCAL_ID_SMALL);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut owner = super::local_id_small_checked_owner(&snapshot, &control, &dag);

    // Another session of the same script text: the foreign binding differs from the
    // check's only in its session, so the damage is observable only in the binding.
    let (_session_b, snapshot_b, control_b) = prepared_script(super::LOCAL_ID_SMALL);
    let dag_b = Dag::build(&snapshot_b, &control_b).unwrap();
    let mut foreign = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot_b,
        &control_b,
        &dag_b,
    );
    foreign.encode(&control_b).unwrap();
    let foreign_binding = foreign
        .solver
        .certificate
        .structural_capture
        .binding()
        .clone();
    audit_ok(&owner.solver.certificate, &snapshot, &control);

    owner
        .solver
        .certificate
        .structural_capture
        .set_capture_binding_for_test(foreign_binding);
    let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(snapshot2.scope().is_live());
    let result = owner.detach_for_check(&snapshot2, &control);
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::AlienRecipe
                ))
            ))
        ),
        "the detach of the damaged capture is rejected"
    );
    assert_eq!(
        drops.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "the owner is disposed on rejection and cannot be used afterwards"
    );
}
#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn retained_prepare_transaction_rejects_and_revokes_on_a_damaged_capture() {
    use super::super::sat::transport::RetainedTransportError;
    let (_session_b, snapshot_b, control_b) = prepared_script(super::LOCAL_ID_SMALL);
    let dag_b = Dag::build(&snapshot_b, &control_b).unwrap();
    let mut foreign = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot_b,
        &control_b,
        &dag_b,
    );
    foreign.encode(&control_b).unwrap();
    let foreign_binding = foreign
        .solver
        .certificate
        .structural_capture
        .binding()
        .clone();

    let (_session, snapshot, control) = prepared_script(super::LOCAL_ID_SMALL);
    for damaged in [false, true] {
        let mut certificate = AudSink::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
        certificate.control = Some(&control);
        if damaged {
            certificate
                .structural_capture
                .set_capture_binding_for_test(foreign_binding.clone());
        }
        let solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
        let mut owner: RetainedEngine<AudSink<'_>> =
            RetainedEngine::from_solver(solver, Var(0).pos());
        let transaction = owner
            .solver
            .initialize_empty_retained_for_test(&snapshot)
            .unwrap();
        let before = owner.solver.replay_storage_for_test();
        let result = owner.prepare_transaction(&snapshot, &transaction, &control);
        if !damaged {
            assert_eq!(
                result,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
                )),
                "the undamaged capture passes the audit; a checking owner stops at the later owner gate"
            );
            continue;
        }
        assert_eq!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::AlienRecipe
                ))
            )),
            "the preparation over the damaged capture is rejected"
        );
        assert_eq!(owner.solver.replay_storage_for_test(), before);
        assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
        assert!(
            owner.solver.transport_health(&control).is_err(),
            "the owner is revoked on rejection"
        );
    }
}
// ---- round 5: kind checks (K1-K3) and per-record damage tests ---------------
//
// Each test captures a real graph through the real producers, asserts the
// undamaged graph passes, changes exactly one field of one record to a value
// that ONLY the check under test rejects, and asserts the exact typed class.

use super::structural_capture::{CapturedAtom, CapturedUfNode, CapturedUfStep};

/// An original `IrId` the audited snapshot's arena does not hold.
fn foreign_term() -> CapturedTerm {
    let (_session, snapshot, _control) =
        prepared_script("(set-logic QF_UF)(declare-const x Bool)(assert x)(check-sat)");
    CapturedTerm::Original(
        snapshot
            .ir_id(snapshot.assertions()[0].term)
            .expect("the second session holds an original term"),
    )
}

fn audit_damaged_encoded_with<F>(script: &str, damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize, &QuerySnapshot),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(
        encoder
            .solver
            .certificate
            .audit_structural_capture(&snapshot, &control)
            .is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    damage(
        &mut encoder.solver.certificate.structural_capture,
        records,
        &snapshot,
    );
    encoder
        .solver
        .certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

fn audit_damaged_solved_with<F>(script: &str, damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize, &QuerySnapshot),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (_answer, mut certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    assert!(
        certificate
            .audit_structural_capture(&snapshot, &control)
            .is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = certificate.structural_capture.introductions().len();
    damage(&mut certificate.structural_capture, records, &snapshot);
    certificate
        .audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

#[cfg(any(feature = "certify", feature = "proofs"))]
fn audit_damaged_delete_with<F>(script: &str, damage: F) -> RetainedPreparationError
where
    F: FnOnce(&mut StructuralCapture, usize, &QuerySnapshot),
{
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate =
        FullRetainedCertificate::with_level(&snapshot, crate::certify::UnsatEvidenceLevel::Full);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|c| panic!("{:?}", c.failure));
    let (_answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    assert!(
        sink.audit_structural_capture(&snapshot, &control).is_ok(),
        "the undamaged capture passes the audit"
    );
    let records = sink.structural_capture.introductions().len();
    damage(&mut sink.structural_capture, records, &snapshot);
    sink.audit_structural_capture(&snapshot, &control)
        .expect_err("the damaged capture is rejected")
}

const EUF_SCRIPT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))";

// ---- K1: a scope reference must name a Scope record --------------------------

#[test]
fn damage_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Definition { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Definition { scope, .. } => *scope = 2, // record 2 is an Atom
            _ => panic!("record {index} is not a Definition"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- R7: per-site scope_kind isolation ---------------------------------------

/// The first record index strictly before `holder` that is not a `Scope`.
fn non_scope_before(capture: &StructuralCapture, holder: usize) -> usize {
    capture
        .introductions()
        .iter()
        .take(holder)
        .position(|recipe| !matches!(recipe, IntroductionRecipe::Scope { .. }))
        .expect("an earlier non-Scope record exists")
}

#[test]
fn damage_rewrite_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Rewrite { .. })
        });
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Rewrite { scope, .. } => *scope = target,
            _ => panic!("record {index} is not a Rewrite"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_term_ite_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::TermIte { .. })
        });
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TermIte { scope, .. } => *scope = target,
            _ => panic!("record {index} is not a TermIte"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_proxy_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Proxy { .. })
        });
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Proxy { scope, .. } => *scope = target,
            _ => panic!("record {index} is not a Proxy"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[test]
fn damage_implied_equality_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_encoded_with(IMPLIED_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::ImpliedEquality { .. })
        });
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::ImpliedEquality { scope, .. } => *scope = target,
            _ => panic!("record {index} is not an ImpliedEquality"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- K2: a derived term index must name a Term record ------------------------

#[test]
fn damage_derived_term_pointed_at_non_term_record_is_invalid() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Atom { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Atom { term, .. } => *term = CapturedTerm::Derived(0), // record 0 is a Scope
            _ => panic!("record {index} is not an Atom"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

const MRANGE_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-const y U)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (or (= y a) (= y b) (= y c)))(check-sat)";

// ---- K3a: a position-0 Orbit must open the next block number -----------------

#[test]
fn damage_orbit_first_block_number_wrong_is_invalid() {
    let error = audit_damaged_encoded_with(MRANGE_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| matches!(recipe, IntroductionRecipe::Orbit(o) if o.position == 0))
            .expect("a position-0 Orbit record exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.block = 1,
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- K3b: a later-position Orbit must name an already-opened block ----------

#[test]
fn damage_orbit_later_block_number_not_opened_is_missing() {
    let error = audit_damaged_encoded_with(MRANGE_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| matches!(recipe, IntroductionRecipe::Orbit(o) if o.position > 0))
            .expect("a later-position Orbit record exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.block += 1,
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B01: OriginalRoot term ---------------------------------------------------

#[test]
fn damage_original_root_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::OriginalRoot { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::OriginalRoot { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not an OriginalRoot"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B02: Rewrite premises must be empty --------------------------------------

#[test]
fn damage_rewrite_with_premise_is_invalid() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Rewrite { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Rewrite { premises, .. } => *premises = Box::new([0]),
            _ => panic!("record {index} is not a Rewrite"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B03: Rewrite scope bound -------------------------------------------------

#[test]
fn damage_rewrite_scope_out_of_range_is_missing() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Rewrite { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Rewrite { scope, .. } => *scope = len,
            _ => panic!("record {index} is not a Rewrite"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B04: Rewrite from / to ---------------------------------------------------

#[test]
fn damage_rewrite_from_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Rewrite { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Rewrite { from, .. } => *from = foreign_term(),
            _ => panic!("record {index} is not a Rewrite"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_rewrite_to_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Rewrite { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Rewrite { to, .. } => *to = foreign_term(),
            _ => panic!("record {index} is not a Rewrite"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B07: Conjunct term -------------------------------------------------------

#[test]
fn damage_conjunct_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Conjunct { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Conjunct { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not a Conjunct"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

const ITE_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(check-sat)";

// ---- B08: TermIte scope bound -------------------------------------------------

#[test]
fn damage_term_ite_scope_out_of_range_is_missing() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::TermIte { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TermIte { scope, .. } => *scope = len,
            _ => panic!("record {index} is not a TermIte"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B09: TermIte term ---------------------------------------------------------

#[test]
fn damage_term_ite_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::TermIte { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TermIte { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not a TermIte"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B10: Proxy scope bound ----------------------------------------------------

#[test]
fn damage_proxy_scope_out_of_range_is_missing() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Proxy { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Proxy { scope, .. } => *scope = len,
            _ => panic!("record {index} is not a Proxy"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B11: Proxy term -------------------------------------------------------------

#[test]
fn damage_proxy_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(ITE_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Proxy { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Proxy { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not a Proxy"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

const IMPLIED_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))";

// ---- B12: ImpliedEquality scope bound ----------------------------------------------

#[test]
fn damage_implied_equality_scope_out_of_range_is_missing() {
    let error = audit_damaged_encoded_with(IMPLIED_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::ImpliedEquality { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::ImpliedEquality { scope, .. } => *scope = len,
            _ => panic!("record {index} is not an ImpliedEquality"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B13: Orbit range_premise bound -------------------------------------------------

#[test]
fn damage_orbit_range_premise_out_of_range_is_missing() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.range_premise = len,
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B15: Orbit member terms ---------------------------------------------------------

#[test]
fn damage_orbit_member_term_out_of_range_is_missing() {
    // members[0] names a record index at the record count: the members loop's
    // check_term rejects it (MissingRecipe) before orbit_members can run. With the
    // loop's check removed, orbit_members rejects the non-original member instead
    // (InvalidRecipe), so the exact class observes the loop's check.
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.members[0] = CapturedTerm::Derived(len),
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- B16: Orbit candidate / fresh -----------------------------------------------------

#[test]
fn damage_orbit_candidate_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.candidate = foreign_term(),
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_orbit_fresh_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => orbit.fresh = foreign_term(),
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B17: Orbit members distinct ---------------------------------------------------------

#[test]
fn damage_orbit_duplicate_members_is_invalid() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => {
                let first = orbit.members[0];
                orbit.members[1] = first;
            }
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B18: Orbit clause literals ----------------------------------------------------------

#[test]
fn damage_orbit_clause_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Orbit(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Orbit(orbit) => {
                orbit.clause[0].atom = CapturedAtom::Term(foreign_term())
            }
            _ => panic!("record {index} is not an Orbit"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B19: Theory scope bound -----------------------------------------------------------------

#[test]
fn damage_theory_scope_out_of_range_is_missing() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => theory.scope = Some(len),
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- Theory scope kind (scope_kind isolation) --------------------------------

#[test]
fn damage_theory_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => theory.scope = Some(target),
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B20: Theory literal/clause lengths ---------------------------------------------------------

#[test]
fn damage_theory_literals_clause_disagree_is_invalid() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => theory.literals = Box::new([]),
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B21: Theory literals -----------------------------------------------------------------------------

#[test]
fn damage_theory_literal_term_foreign_is_alien() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => {
                theory.literals[0] = CapturedUfNode::Term(foreign_term());
            }
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B22: Theory steps ----------------------------------------------------------------------------------

#[test]
fn damage_theory_step_node_foreign_is_alien() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => {
                theory.steps[0] = CapturedUfStep::EqualityTrue {
                    node: CapturedUfNode::Term(foreign_term()),
                };
            }
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B23: Theory clause ------------------------------------------------------------------------------------

#[test]
fn damage_theory_clause_term_foreign_is_alien() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Theory(_))
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Theory(theory) => {
                theory.clause[0].atom = CapturedAtom::Term(foreign_term());
            }
            _ => panic!("record {index} is not a Theory"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B24: TrustedLearned scope bound ---------------------------------------------------------------------------

#[test]
fn damage_trusted_learned_scope_out_of_range_is_missing() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty()
                )
            })
            .expect("a TrustedLearned with a clause exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TrustedLearned { scope, .. } => *scope = Some(len),
            _ => panic!("record {index} is not a TrustedLearned"),
        };
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

// ---- TrustedLearned scope kind (scope_kind isolation) ------------------------

#[test]
fn damage_trusted_learned_scope_pointed_at_non_scope_record_is_invalid() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty()
                )
            })
            .expect("a TrustedLearned with a clause exists");
        let target = non_scope_before(capture, index);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TrustedLearned { scope, .. } => *scope = Some(target),
            _ => panic!("record {index} is not a TrustedLearned"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B25: TrustedLearned clause ----------------------------------------------------------------------------------

#[test]
fn damage_trusted_learned_clause_term_foreign_is_alien() {
    let error = audit_damaged_solved_with(EUF_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty()
                )
            })
            .expect("a TrustedLearned with a clause exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::TrustedLearned { clause, .. } => {
                clause[0].atom = CapturedAtom::Term(foreign_term());
            }
            _ => panic!("record {index} is not a TrustedLearned"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B29: Delete clause ordinal ---------------------------------------------------------------------------------------

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_delete_clause_ordinal_beyond_record_is_invalid() {
    let error = audit_damaged_delete_with(NORM_DELETE_SCRIPT, |capture, _len, _snapshot| {
        let delete = find_record(capture, |r| matches!(r, IntroductionRecipe::Delete { .. }));
        match &mut capture.introductions_mut_for_test()[delete] {
            IntroductionRecipe::Delete { clauses, .. } => clauses[0].1 = 1,
            _ => panic!("record {delete} is not a Delete"),
        };
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

// ---- B30: Final premise bound ------------------------------------------------------------------------------------------

#[test]
fn damage_final_premise_out_of_range_is_missing() {
    let error = audit_damaged_solved_with(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)",
        |capture, len, _snapshot| {
            let index = find_record(capture, |recipe| {
                matches!(recipe, IntroductionRecipe::Final { .. })
            });
            match &mut capture.introductions_mut_for_test()[index] {
                IntroductionRecipe::Final { premise, .. } => *premise = len,
                _ => panic!("record {index} is not a Final"),
            };
        },
    );
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

const ASSUME_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat-assuming ((not q)))";

// ---- B32: Scope assumption terms ------------------------------------------------------------------------------------------

fn assume_assumption_index(capture: &StructuralCapture) -> usize {
    capture
        .introductions()
        .iter()
        .position(|recipe| {
            matches!(
                recipe,
                IntroductionRecipe::Scope { assumptions, .. } if !assumptions.is_empty()
            )
        })
        .expect("a Scope with assumptions exists")
}

#[test]
fn damage_scope_assumption_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(ASSUME_SCRIPT, |capture, _len, _snapshot| {
        let index = assume_assumption_index(capture);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Scope { assumptions, .. } => assumptions[0].term = foreign_term(),
            _ => panic!("record {index} is not a Scope"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_scope_assumption_atom_foreign_is_alien() {
    let error = audit_damaged_encoded_with(ASSUME_SCRIPT, |capture, _len, _snapshot| {
        let index = assume_assumption_index(capture);
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Scope { assumptions, .. } => assumptions[0].atom = foreign_term(),
            _ => panic!("record {index} is not a Scope"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B35: Definition / DefaultEncoding auxiliaries ---------------------------------------------------------------------------------

#[test]
fn damage_definition_auxiliary_foreign_is_alien() {
    let error = audit_damaged_encoded_with(IMPLIED_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::DefaultEncoding { auxiliaries, .. } if !auxiliaries.is_empty()
                )
            })
            .expect("a DefaultEncoding with auxiliaries exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::DefaultEncoding { auxiliaries, .. } => {
                auxiliaries[0].1 = foreign_term()
            }
            _ => panic!("record {index} is not a DefaultEncoding"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B36: Term record arguments -----------------------------------------------------------------------------------------------------

#[test]
fn damage_term_argument_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = capture
            .introductions()
            .iter()
            .position(|recipe| {
                matches!(
                    recipe,
                    IntroductionRecipe::Term { arguments, .. } if !arguments.is_empty()
                )
            })
            .expect("a Term with arguments exists");
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Term { arguments, .. } => arguments[0] = foreign_term(),
            _ => panic!("record {index} is not a Term"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B37: Atom term ---------------------------------------------------------------------------------------------------------------------

#[test]
fn damage_atom_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Atom { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Atom { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not an Atom"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B38: EqualityAtom terms --------------------------------------------------------------------------------------------------------------

#[test]
fn damage_equality_atom_left_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::EqualityAtom { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::EqualityAtom { left, .. } => *left = foreign_term(),
            _ => panic!("record {index} is not an EqualityAtom"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_equality_atom_right_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::EqualityAtom { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::EqualityAtom { right, .. } => *right = foreign_term(),
            _ => panic!("record {index} is not an EqualityAtom"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- B39: Alias term ------------------------------------------------------------------------------------------------------------------------------

#[test]
fn damage_alias_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(SYMMETRY_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::Alias { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::Alias { term, .. } => *term = foreign_term(),
            _ => panic!("record {index} is not an Alias"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

const EQALIAS3_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const p Bool)(declare-fun f (Bool) U)(declare-const z U)(assert (= (f p) z))(assert (= z (f (= true p))))(check-sat)";

// ---- B40: EqualityAlias terms ------------------------------------------------------------------------------------------------------------------------------

#[test]
fn damage_equality_alias_left_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(EQALIAS3_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::EqualityAlias { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::EqualityAlias { left, .. } => *left = foreign_term(),
            _ => panic!("record {index} is not an EqualityAlias"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_equality_alias_right_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(EQALIAS3_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::EqualityAlias { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::EqualityAlias { right, .. } => *right = foreign_term(),
            _ => panic!("record {index} is not an EqualityAlias"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

const NORM_SCRIPT: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)";

// ---- B41: ReflexiveEquality terms -------------------------------------------------------------------------------------------------------------------------------

#[test]
fn damage_reflexive_equality_left_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(NORM_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::ReflexiveEquality { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::ReflexiveEquality { left, .. } => *left = foreign_term(),
            _ => panic!("record {index} is not a ReflexiveEquality"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

#[test]
fn damage_reflexive_equality_right_term_foreign_is_alien() {
    let error = audit_damaged_encoded_with(NORM_SCRIPT, |capture, _len, _snapshot| {
        let index = find_record(capture, |recipe| {
            matches!(recipe, IntroductionRecipe::ReflexiveEquality { .. })
        });
        match &mut capture.introductions_mut_for_test()[index] {
            IntroductionRecipe::ReflexiveEquality { right, .. } => *right = foreign_term(),
            _ => panic!("record {index} is not a ReflexiveEquality"),
        };
    });
    assert_eq!(&ReplayIncompatibility::AlienRecipe, reason(&error));
}

// ---- Round 6: stored-transient-link checks (L1-L4) --------------------------

const LINK_CACHED: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)",
    "(declare-fun f (U) U)(declare-fun g (U) U)",
    "(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))",
    "(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))",
    "(check-sat-assuming (ab bc))",
);
const LINK_UNCACHED: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun r () Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))";

/// Run the real check through the real SAT core and assert the finished capture
/// holds stored transient links, no pending submission, and passes the audit.
fn audit_links_pass_on(script: &str) {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (_answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    let capture = &certificate.structural_capture;
    assert!(
        !capture.links().is_empty(),
        "the graph holds at least one stored transient link"
    );
    assert!(
        capture.pending_links().is_empty(),
        "a pending submission outlived the check"
    );
    eprintln!("LINKS script-count={}", capture.links().len());
    audit_ok(&certificate, &snapshot, &control);
}

#[test]
fn audit_links_pass_on_the_cached_explanation_capture() {
    audit_links_pass_on(LINK_CACHED);
}

#[test]
fn audit_links_pass_on_the_uncached_explanation_capture() {
    audit_links_pass_on(LINK_UNCACHED);
}

#[test]
fn audit_links_pass_on_the_combined_fixture_first_check() {
    let (_session, snapshot, control) =
        prepared_script(super::retained_combined_fixture_tests::COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner =
        super::retained_combined_fixture_tests::combined_checked_owner(&snapshot, &control, &dag);
    let capture = &owner.solver.certificate.structural_capture;
    assert!(
        !capture.links().is_empty(),
        "the steered learner's stored clause holds a stored transient link"
    );
    assert!(
        capture.pending_links().is_empty(),
        "a pending submission outlived the check"
    );
    eprintln!("COMBINED LINKS count={}", capture.links().len());
    audit_ok(&owner.solver.certificate, &snapshot, &control);
}

#[test]
fn damage_link_record_out_of_range_is_missing() {
    let error = audit_damaged_solved_with(LINK_CACHED, |capture, len, _snapshot| {
        let links = capture.links_mut_for_test();
        assert!(!links.is_empty(), "the capture holds a stored link");
        links[0].record = len;
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_link_record_pointed_at_a_non_transient_record_is_invalid() {
    let error = audit_damaged_solved_with(LINK_CACHED, |capture, _len, _snapshot| {
        let alien = (0..capture.introductions().len())
            .find(|&i| {
                !matches!(
                    &capture.introductions()[i],
                    IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
                )
            })
            .expect("a non-transient record exists");
        let links = capture.links_mut_for_test();
        assert!(!links.is_empty(), "the capture holds a stored link");
        assert_ne!(links[0].record, alien);
        links[0].record = alien;
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn damage_link_artifact_unowned_is_missing() {
    let unowned = crate::engine::artifact::ArtifactId::unowned_for_test();
    let error = audit_damaged_solved_with(LINK_CACHED, |capture, _len, _snapshot| {
        assert!(
            !capture.artifacts().iter().any(|owned| owned.id == unowned),
            "the unowned id has no owned entry"
        );
        let links = capture.links_mut_for_test();
        assert!(!links.is_empty(), "the capture holds a stored link");
        links[0].artifact = unowned;
    });
    assert_eq!(&ReplayIncompatibility::MissingRecipe, reason(&error));
}

#[test]
fn damage_pending_submission_outliving_its_check_is_invalid() {
    let error = audit_damaged_solved_with(LINK_CACHED, |capture, _len, _snapshot| {
        let pending = capture.pending_links_mut_for_test();
        assert!(
            pending.is_empty(),
            "the finished check has no pending submission"
        );
        pending.push(PendingTransient {
            handle: crate::certify::AcceptedStepId::new(0, crate::certify::StepId::new(0)),
            recipe: IntroductionRecipe::TrustedLearned {
                clause: Box::new([]),
                scope: None,
            },
            seq: 0,
            raw: Some(Box::new([])),
        });
    });
    assert_eq!(&ReplayIncompatibility::InvalidRecipe, reason(&error));
}

/// Pin the audit's poll count on a real linked graph: stopping the control on the
/// k-th poll aborts the audit for every k from 1 to the total, and total + 1
/// polls finish it. Total = records + metadata + clauses + owned artifacts +
/// normalizations + links + 1 (one poll per walked entry, plus the final poll).
#[test]
fn audit_polls_pinned_on_the_cached_explanation_capture() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (_session, snapshot, control) = prepared_script(LINK_CACHED);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (_answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    let capture = &certificate.structural_capture;
    assert!(!capture.links().is_empty(), "the graph holds a stored link");
    let (records, metadata, clauses, artifacts, normalizations, links) = (
        capture.introductions().len(),
        capture.metadata().len(),
        capture.clauses().len(),
        capture.artifacts().len(),
        capture.normalizations().len(),
        capture.links().len(),
    );
    let total = records + metadata + clauses + artifacts + normalizations + links + 1;
    eprintln!(
        "AUDIT POLLS total={total} = records {records} + metadata {metadata} + clauses {clauses} + artifacts {artifacts} + normalizations {normalizations} + links {links} + 1"
    );
    for k in 1..=total + 1 {
        let ticks = Rc::new(Cell::new(0usize));
        let counter = Rc::clone(&ticks);
        let stop_control = CheckControl::with_test_clock(
            &crate::query::CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..crate::query::CheckLimits::default()
            },
            move || {
                let n = counter.get() + 1;
                counter.set(n);
                if n >= k {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let result = certificate.audit_structural_capture(&snapshot, &stop_control);
        if k <= total {
            match result {
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))) => {}
                other => panic!("stopping on the {k}-th poll must abort the audit, got {other:?}"),
            }
        } else {
            assert!(
                result.is_ok(),
                "the audit completes in {total} polls, one more finishes: {result:?}"
            );
        }
    }
}
