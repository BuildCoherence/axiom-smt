// Regression for the intrinsic local artifact id on a retained owner's
// second check: the retirement transition inserts each retired selector's
// unit under `ArtifactId::LOCAL`, whose root normalization event names the
// local id as source. The local id has no registry entry, so a capture hook
// given it owns nothing and does not fail.
use crate::engine::retained::{ReplayIncompatibility, RetainedTables};
use crate::engine::sat::certificate::RootNormalizationOutcome;

const LOCAL_ID_SMALL: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-const p Bool)(declare-const q Bool)",
    "(push 1)",
    "(assert (or (not p) q))",
    "(check-sat)",
);

/// One assertion in a pushed scope: the first check is SAT, the second check
/// pops the scope, retiring its selector.
fn local_id_small_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let activation = encoder.engine.solver.certificate.activation_prefix();
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(matches!(answer, SolveResult::Sat));
    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    RetainedEngine::from_solver(solver, true_lit)
}

/// What the second-check retirement transition reads off the capture: the
/// latched failure, the audit's result on the capture, whether a captured
/// normalization event or clause names the local id, and the ids holding an
/// owned artifact entry.
#[derive(Clone, Debug)]
struct SecondCheckObservation {
    latched: Option<ReplayIncompatibility>,
    audit: Result<(), RetainedPreparationError>,
    names_local: bool,
    owned: Vec<ArtifactId>,
    local_context: Option<ArtifactId>,
    clause_artifacts: Vec<ArtifactId>,
}
/// Drive the second check through the retained transport (detach, attach a
/// fresh checking certificate, purge, map, schedule, census, approvals,
/// seal) and run `retire_after_replay`. Returns, read inside the retirement
/// transition: the capture's latched failure, the audit's result on the
/// capture, whether a captured normalization event or clause names the local
/// id, and the ids holding an owned artifact entry.
fn local_id_second_check<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot2: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> Option<SecondCheckObservation> {
    let (detached, _old_certificate) = owner.detach_for_check(snapshot2, control).expect("detach");
    let mut next = RetainedCheckingCertificate::with_level(snapshot2, UnsatEvidenceLevel::Lemma);
    next.control = Some(control);
    let attached = detached.attach(next, snapshot2, control).expect("attach");
    let mut purged = attached.purge(snapshot2, control).expect("purge");
    let capture = purged.take_structural_capture_for_test().unwrap();
    let mut solver = purged.into_solver_for_test();
    solver
        .bind_certificate_map(snapshot2)
        .expect("bind_certificate_map");
    let mut census = solver
        .checked_occurrences(snapshot2)
        .expect("checked_occurrences");
    structural_capture_tests::replay_approval_tests::accept_census_atoms(
        &mut census,
        &capture,
        snapshot2,
    );
    for ordinal in 0..census.len() {
        let occurrence = census.occurrence(ordinal).unwrap();
        let semantic = census.emission(&occurrence).unwrap().semantic().to_vec();
        census.certificate().raw_pending = Some(semantic);
        census.approve(occurrence).unwrap();
    }
    let completion = census.seal_retirement().expect("seal_retirement accepts");

    let seen = std::rc::Rc::new(std::cell::RefCell::new(None::<SecondCheckObservation>));
    let observed = std::rc::Rc::clone(&seen);
    solver.after_retirement_for_test(move |s| {
        let capture = &s.certificate.structural_capture;
        let names_local = capture.normalizations().iter().any(|event| {
            event.source_artifact.is_local()
                || event.reasons.iter().any(|&(_, id)| id.is_local())
                || matches!(
                    event.outcome,
                    RootNormalizationOutcome::Simplified(id) if id.is_local()
                )
        }) || capture
            .clauses()
            .iter()
            .any(|clause| clause.artifact.is_local());
        let owned: Vec<ArtifactId> = capture
            .artifacts()
            .iter()
            .map(|artifact| artifact.id)
            .collect();
        let clause_artifacts: Vec<ArtifactId> = capture
            .clauses()
            .iter()
            .map(|clause| clause.artifact)
            .collect();
        let local_context = capture.local_context();
        *observed.borrow_mut() = Some(SecondCheckObservation {
            latched: capture.failure(),
            audit: capture.audit_structure(snapshot2, control),
            names_local,
            owned,
            local_context,
            clause_artifacts,
        });
    });
    let _ = solver.retire_after_replay(snapshot2, control, completion);
    let result = (*seen.borrow()).clone();
    result
}

#[test]
fn retained_second_check_capture_survives_the_retirement_transition() {
    let (mut session, snapshot, control) = prepared_script(LOCAL_ID_SMALL);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = local_id_small_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(snapshot2.scope().is_live());
    let SecondCheckObservation { latched, .. } =
        local_id_second_check(owner, &snapshot2, &control).expect("transition ran");
    assert_eq!(
        latched, None,
        "the retirement transition latched a capture failure"
    );
}

#[test]
fn retained_second_check_local_normalization_is_recorded_without_an_owned_entry() {
    let (mut session, snapshot, control) = prepared_script(LOCAL_ID_SMALL);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = local_id_small_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(snapshot2.scope().is_live());
    let SecondCheckObservation {
        latched,
        names_local,
        owned,
        ..
    } = local_id_second_check(owner, &snapshot2, &control).expect("transition ran");
    assert_eq!(
        latched, None,
        "the retirement transition latched a capture failure"
    );
    assert!(
        names_local,
        "no captured normalization event of the second check names the local id"
    );
    assert!(
        owned.iter().all(|id| !id.is_local()),
        "an owned artifact entry exists for the local id"
    );
}

#[test]
fn retained_second_check_capture_audits_clean_on_the_local_id() {
    let (mut session, snapshot, control) = prepared_script(LOCAL_ID_SMALL);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = local_id_small_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(snapshot2.scope().is_live());
    let SecondCheckObservation {
        latched,
        audit,
        names_local,
        ..
    } = local_id_second_check(owner, &snapshot2, &control).expect("transition ran");
    assert_eq!(
        latched, None,
        "the retirement transition latched a capture failure"
    );
    assert_eq!(
        audit,
        Ok(()),
        "the audit rejects the local id the second check's capture names"
    );
    assert!(
        names_local,
        "no captured event or clause of the second check names the local id"
    );
}

/// Evidence for the local-context rule decision: the second check records its
/// local context as a real registry id, records no clause at all, and the audit
/// passes — so the existing clause-artifact check already covers every clause
/// artifact shape, and the recorded context itself is write-only context with no
/// stored field to cross-check it against. Prints the ids.
#[test]
fn retained_second_check_local_context_evidence() {
    let (mut session, snapshot, control) = prepared_script(LOCAL_ID_SMALL);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = local_id_small_checked_owner(&snapshot, &control, &dag);
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(snapshot2.scope().is_live());
    let SecondCheckObservation {
        latched,
        audit,
        owned,
        local_context,
        clause_artifacts,
        ..
    } = local_id_second_check(owner, &snapshot2, &control).expect("transition ran");
    assert_eq!(
        latched, None,
        "the retirement transition latched a capture failure"
    );
    assert_eq!(
        audit,
        Ok(()),
        "the audit rejects the second check's local-context capture"
    );
    let context = local_context.expect("the second check records its local context");
    assert!(
        !context.is_local(),
        "the recorded local context is the intrinsic local id: {context:?}"
    );
    assert!(
        clause_artifacts.is_empty(),
        "the second check's capture records clauses under the local context: {clause_artifacts:?}"
    );
    eprintln!(
        "LOCAL-ID EVIDENCE local_context={context:?} clause_artifacts={clause_artifacts:?} owned={owned:?}"
    );
}
