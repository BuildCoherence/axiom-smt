// What a retained checked owner does on the check after its first check
// answered Unsat: a live scope whose selector is false at the root refuses
// the second check at detach, typed and non-consuming, with the owner left
// for a cold replacement; a popped scope whose selector is false at the root
// passes detach, admits that unit as the census's single administrative
// occurrence, and completes the seal and the retirement, after the owner
// moved; an unsat under assumptions only falsifies no scope selector at the
// root, and the second check passes the whole retained transport into
// selector retirement.
use crate::certify::TransientCertificateFailure;
use crate::engine::lit::LBool;
use crate::engine::retained::{DisposalProbe, RetainedPreparationError, ReuseRejection};
use crate::engine::sat::transport::RetainedTransportError;

/// One unsat first check through the retained checking producer, handed to
/// the owner a session would retain. Returns the owner and its selector
/// variables.
fn unsat_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> (RetainedEngine<RetainedCheckingCertificate<'a>>, Vec<Var>) {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    let transaction = encoder.solver.consuming_retained_transaction_for_test();
    let view = encoder
        .solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    let selectors: Vec<Var> = view.selector_variables().collect();
    let activation = encoder.engine.solver.certificate.activation_prefix();
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    assert!(
        matches!(answer, SolveResult::Unsat),
        "first check answered {answer:?}"
    );
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(!encoder.solver.certificate.failed());
    let true_lit = encoder.true_lit;
    let solver = encoder.engine.0.solver;
    (RetainedEngine::from_solver(solver, true_lit), selectors)
}

/// The second check at `detach_for_check`, observed to refuse. `detach_for_check`
/// takes the owner by value, so the refusal disposes it; the returned probe
/// counts that disposal.
fn refused_at_detach<'a>(
    mut owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot2: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> (
    RetainedTransportError<TransientCertificateFailure>,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
) {
    let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    let error = match owner.detach_for_check(snapshot2, control) {
        Err(error) => error,
        Ok(_) => panic!("second check accepted at detach"),
    };
    (error, drops)
}

/// The answer of a cold replacement owner on the second snapshot: unsat with
/// a valid ledger.
fn cold_unsat(snapshot: &QuerySnapshot, control: &CheckControl) {
    let mut stats = EngineStats::default();
    let result = solve_retained(
        snapshot,
        control,
        &mut stats,
        RetainedEngine::new(DisabledCertificateSink),
    );
    match result.answer {
        EngineAnswer::Unsat(ledger) => ledger.validate_for(snapshot).unwrap(),
        EngineAnswer::Sat(_) => panic!("cold replacement answered Sat"),
        EngineAnswer::Rejected(_) => panic!("cold replacement rejected"),
        EngineAnswer::Stopped(_) => panic!("cold replacement stopped"),
        EngineAnswer::Incomplete => panic!("cold replacement incomplete"),
        EngineAnswer::CertificateFailure(_) => panic!("cold replacement certificate failure"),
    }
}

/// The moves of an accepted second check; each move's success is expected as
/// it runs. Reads inside the retirement transition: the root trail, each
/// pre-retirement selector's root state, and the installed activation.
struct AcceptedSecondCheck {
    census_records: usize,
    activation: Vec<Lit>,
    post_root_trail: Vec<(&'static str, Lit)>,
    post_selector_roots: Vec<(u32, LBool, u32, bool, ArtifactId)>,
}

fn accepted_second_check<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'a>>,
    snapshot2: &'a QuerySnapshot,
    control: &'a CheckControl,
    selectors: &[Var],
) -> AcceptedSecondCheck {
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
    let census_records = census.len();
    for ordinal in 0..census_records {
        let occurrence = census.occurrence(ordinal).unwrap();
        if !census.administrative_for_test(&occurrence) {
            let semantic = census.emission(&occurrence).unwrap().semantic().to_vec();
            census.certificate().raw_pending = Some(semantic);
        }
        census.approve(occurrence).unwrap();
    }
    let completion = census.seal_retirement().expect("seal_retirement");
    let (retired, activation) = solver
        .retire_after_replay(snapshot2, control, completion)
        .expect("retire_after_replay");
    let mut post_selector_roots = Vec::new();
    for var in selectors {
        let (neg_value, level, unit, artifact) = retired.retired_selector_root_for_test(*var);
        post_selector_roots.push((var.0, neg_value, level, unit, artifact));
    }
    AcceptedSecondCheck {
        census_records,
        activation,
        post_root_trail: retired.root_reason_kinds_for_test(),
        post_selector_roots,
    }
}

#[test]
fn false_root_scope_selector_refuses_second_check_at_detach() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, selectors) = unsat_checked_owner(&snapshot, &control, &dag);
    assert_eq!(
        selectors.len(),
        2,
        "root-scope check has root selector and query selector"
    );
    let (snapshot2, control2) = append_prepared(&mut session, "(check-sat)");
    let (error, drops) = refused_at_detach(owner, &snapshot2, &control);
    assert_eq!(
        error,
        RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidSelector
        ))
    );
    assert_eq!(
        drops.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "owner disposed exactly once on the refusal"
    );
    cold_unsat(&snapshot2, &control2);
}

#[test]
fn false_root_scope_selector_with_more_assertions_refuses_second_check_at_detach() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, selectors) = unsat_checked_owner(&snapshot, &control, &dag);
    assert_eq!(
        selectors.len(),
        2,
        "root-scope check has root selector and query selector"
    );
    let (snapshot2, control2) = append_prepared(&mut session, "(assert q)(check-sat)");
    let (error, drops) = refused_at_detach(owner, &snapshot2, &control);
    assert_eq!(
        error,
        RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidSelector
        ))
    );
    assert_eq!(
        drops.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "owner disposed exactly once on the refusal"
    );
    cold_unsat(&snapshot2, &control2);
}

#[test]
fn false_pushed_scope_selector_refuses_same_scope_second_check_at_detach() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, selectors) = unsat_checked_owner(&snapshot, &control, &dag);
    assert_eq!(
        selectors.len(),
        3,
        "pushed-scope check has root, scope, and query selectors"
    );
    let (snapshot2, control2) = append_prepared(&mut session, "(check-sat)");
    let (error, drops) = refused_at_detach(owner, &snapshot2, &control);
    assert_eq!(
        error,
        RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidSelector
        ))
    );
    assert_eq!(
        drops.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "owner disposed exactly once on the refusal"
    );
    cold_unsat(&snapshot2, &control2);
}

#[test]
fn false_popped_scope_selector_second_check_admits_administrative_unit_and_retires() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (owner, selectors) = unsat_checked_owner(&snapshot, &control, &dag);
    assert_eq!(
        selectors.len(),
        3,
        "pushed-scope check has root, scope, and query selectors"
    );
    let (snapshot2, _control2) = append_prepared(&mut session, "(pop 1)(check-sat)");
    // The second check's owner moves, following `accepted_second_check`: the
    // popped scope's selector unit is now admitted as an administrative census
    // occurrence instead of refusing the census, so every non-administrative
    // occurrence approves and the seal and the retirement succeed.
    let (detached, _old_certificate) = owner
        .detach_for_check(&snapshot2, &control)
        .expect("detach");
    let mut next = RetainedCheckingCertificate::with_level(&snapshot2, UnsatEvidenceLevel::Lemma);
    next.control = Some(&control);
    let attached = detached.attach(next, &snapshot2, &control).expect("attach");
    let mut purged = attached.purge(&snapshot2, &control).expect("purge");
    let capture = purged.take_structural_capture_for_test().unwrap();
    let mut solver = purged.into_solver_for_test();
    solver
        .bind_certificate_map(&snapshot2)
        .expect("bind_certificate_map");
    let mut census = solver
        .checked_occurrences(&snapshot2)
        .expect("checked_occurrences");
    structural_capture_tests::replay_approval_tests::accept_census_atoms(
        &mut census,
        &capture,
        &snapshot2,
    );
    assert!(census.len() > 0, "the census is taken");
    let mut administrative = Vec::new();
    for ordinal in 0..census.len() {
        let occurrence = census.occurrence(ordinal).unwrap();
        if census.administrative_for_test(&occurrence) {
            let emission = census.emission(&occurrence).unwrap();
            assert!(emission.semantic().is_empty());
            let raw = emission.raw().to_vec();
            assert_eq!(
                raw.len(),
                1,
                "the administrative unit is a single selector negative"
            );
            administrative.push(raw[0]);
        } else {
            let semantic = census.emission(&occurrence).unwrap().semantic().to_vec();
            census.certificate().raw_pending = Some(semantic);
        }
        census.approve(occurrence).unwrap();
    }
    assert_eq!(
        administrative.len(),
        1,
        "exactly the popped scope's selector unit is administrative"
    );
    let unit = administrative[0];
    let popped = selectors
        .iter()
        .find(|selector| selector.neg() == unit)
        .unwrap_or_else(|| {
            panic!(
                "administrative unit {unit:?} is no selector's negation; selectors {selectors:?}"
            )
        });
    let completion = census.seal_retirement().expect("seal_retirement");
    let (retired, activation) = solver
        .retire_after_replay(&snapshot2, &control, completion)
        .expect("retire_after_replay");
    let (value, level, is_unit, artifact) = retired.retired_selector_root_for_test(*popped);
    assert_eq!(value, LBool::True);
    assert_eq!(level, 0);
    assert!(is_unit);
    assert_eq!(artifact, ArtifactId::LOCAL);
    assert!(!activation.contains(&popped.pos()));
}

#[test]
fn assumption_only_unsat_second_check_accepted() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(assert (or (not a) (not b)))(check-sat-assuming (a b))",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let (snapshot2, _control2) = append_prepared(&mut session, "(check-sat)");
    let (owner, selectors) = unsat_checked_owner(&snapshot, &control, &dag);
    assert_eq!(
        selectors.len(),
        2,
        "root-scope check has root selector and query selector"
    );
    let accepted = accepted_second_check(owner, &snapshot2, &control, &selectors);
    let (scope, query) = (selectors[0], selectors[1]);
    assert!(accepted.census_records > 0);
    assert_eq!(accepted.activation.len(), 2);
    assert_eq!(accepted.activation[0], scope.pos());
    assert!(!selectors.contains(&accepted.activation[1].var()));
    assert_eq!(
        accepted.post_root_trail.last().copied(),
        Some(("unit", query.neg()))
    );
    assert_eq!(
        accepted.post_selector_roots,
        vec![
            (scope.0, LBool::Undef, 1, false, ArtifactId::LOCAL),
            (query.0, LBool::True, 0, true, ArtifactId::LOCAL),
        ]
    );
}
