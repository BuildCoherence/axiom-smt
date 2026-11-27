use crate::engine::sat::SolveResult;

type RetainedCertificate<'a> =
    CheckingCertificate<'a, sat::certificate::NoLrat, crate::engine::retained::RetainedTables>;

fn constant_assertion_producer<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> Encoder<'a, RetainedCertificate<'a>> {
    let mut certificate = CheckingCertificate::<
        sat::certificate::NoLrat,
        crate::engine::retained::RetainedTables,
    >::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure))
}

fn cold_encode_script(script: &str) -> Result<SolveResult, EncodeAbort> {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = constant_assertion_producer(&snapshot, &control, &dag);
    encoder.encode(&control)?;
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    Ok(encoder
        .solver
        .solve(&activation, &mut || control.poll().is_err()))
}

fn nonretained_checked_answer(script: &str) -> Result<SolveResult, EncodeAbort> {
    let (_session, snapshot, control) = prepared_script(script);
    let mut stats = EngineStats::default();
    let (answer, _site) =
        solve_with_evidence(&snapshot, &control, &mut stats, UnsatEvidenceLevel::Lemma);
    match answer {
        EngineAnswer::Sat(_) => Ok(SolveResult::Sat),
        EngineAnswer::Unsat(_) => Ok(SolveResult::Unsat),
        EngineAnswer::CertificateFailure(_) => Err(EncodeAbort::Certificate),
        EngineAnswer::Rejected(_) => Err(EncodeAbort::Projection),
        EngineAnswer::Stopped(reason) => Err(EncodeAbort::Stopped(reason)),
        EngineAnswer::Incomplete => Err(EncodeAbort::Projection),
    }
}

fn session_check_statuses(script: &str) -> Vec<crate::session::CheckStatus> {
    let mut session = Session::new();
    let mut reader = SExprReader::new("retained.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut statuses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            statuses.push(session.check_prepared(prepared).unwrap());
        }
    }
    statuses
}

fn status_answer(status: crate::session::CheckStatus) -> Result<SolveResult, EncodeAbort> {
    match status {
        crate::session::CheckStatus::Sat => Ok(SolveResult::Sat),
        crate::session::CheckStatus::Unsat => Ok(SolveResult::Unsat),
        crate::session::CheckStatus::Unknown(_) => Err(EncodeAbort::Certificate),
    }
}

fn assert_same_answer(
    retained: Result<SolveResult, EncodeAbort>,
    nonretained: Result<SolveResult, EncodeAbort>,
    expected: SolveResult,
) {
    assert!(retained.is_ok(), "retained answer is not Ok");
    assert!(nonretained.is_ok(), "non-retained answer is not Ok");
    assert_eq!(retained.unwrap(), expected);
    assert_eq!(nonretained.unwrap(), expected);
}

const SHAPE_SCRIPTS: &[(&str, &str)] = &[
    (
        "negated_identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (not (= x x)))(check-sat)",
    ),
    (
        "identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (= x x))(check-sat)",
    ),
    (
        "duplicate_identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (= x x))(assert (= x x))(check-sat)",
    ),
    (
        "duplicate_negated_identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (not (= x x)))(assert (not (= x x)))(check-sat)",
    ),
    (
        "identity_then_negated_identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (= x x))(assert (not (= x x)))(check-sat)",
    ),
    (
        "negated_then_double_negated_identity",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (not (= x x)))(assert (not (not (= x x))))(check-sat)",
    ),
    (
        "duplicate_equality",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(assert (= a b))(assert (= a b))(check-sat)",
    ),
    (
        "equality_then_double_negated_equality",
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(assert (= a b))(assert (not (not (= a b))))(check-sat)",
    ),
    (
        "true",
        "(set-logic QF_UF)(assert true)(check-sat)",
    ),
    (
        "true_then_false",
        "(set-logic QF_UF)(assert true)(assert false)(check-sat)",
    ),
];

#[test]
fn retained_cold_constant_shapes_match_checked_answers() {
    let expected = [
        SolveResult::Unsat,
        SolveResult::Sat,
        SolveResult::Sat,
        SolveResult::Unsat,
        SolveResult::Unsat,
        SolveResult::Unsat,
        SolveResult::Sat,
        SolveResult::Sat,
        SolveResult::Sat,
        SolveResult::Unsat,
    ];
    for ((name, script), answer) in SHAPE_SCRIPTS.iter().zip(expected) {
        assert_eq!(cold_encode_script(script).unwrap(), answer, "{name}");
        assert_eq!(
            nonretained_checked_answer(script).unwrap(),
            answer,
            "{name}"
        );
    }
}

#[test]
fn retained_cold_false_then_true_identity_unsat() {
    let result = cold_encode_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x0 () U)(assert (not (= x0 x0)))(assert (not (not (= x0 x0))))(check-sat)",
    );
    assert!(matches!(result, Ok(SolveResult::Unsat)));
}

#[test]
fn retained_cold_single_negated_identity_unsat() {
    let result = cold_encode_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x0 () U)(assert (not (= x0 x0)))(check-sat)",
    );
    assert!(matches!(result, Ok(SolveResult::Unsat)));
}

#[test]
fn retained_cold_negated_identity_unsat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[0].1),
        Ok(SolveResult::Unsat)
    ));
}

#[test]
fn retained_cold_identity_sat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[1].1),
        Ok(SolveResult::Sat)
    ));
}

#[test]
fn retained_cold_duplicate_identity_sat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[2].1),
        Ok(SolveResult::Sat)
    ));
}

#[test]
fn retained_cold_duplicate_negated_identity_unsat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[3].1),
        Ok(SolveResult::Unsat)
    ));
}

#[test]
fn retained_cold_identity_then_negated_unsat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[4].1),
        Ok(SolveResult::Unsat)
    ));
}

#[test]
fn retained_cold_negated_then_double_negated_unsat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[5].1),
        Ok(SolveResult::Unsat)
    ));
}

#[test]
fn retained_cold_duplicate_equality_sat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[6].1),
        Ok(SolveResult::Sat)
    ));
}

#[test]
fn retained_cold_equality_then_double_negated_sat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[7].1),
        Ok(SolveResult::Sat)
    ));
}

#[test]
fn retained_cold_true_constant_sat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[8].1),
        Ok(SolveResult::Sat)
    ));
}

#[test]
fn retained_cold_true_and_false_unsat() {
    assert!(matches!(
        cold_encode_script(SHAPE_SCRIPTS[9].1),
        Ok(SolveResult::Unsat)
    ));
}

#[test]
fn retained_cold_refuting_then_ordinary_equality_unsat() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(assert (not (= a a)))(assert (= a b))(check-sat)";
    let retained = cold_encode_script(script);
    let nonretained = nonretained_checked_answer(script);
    assert_same_answer(retained, nonretained, SolveResult::Unsat);
}

#[test]
fn retained_cold_second_refuting_assertion_unsat() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(declare-fun y () U)(assert (not (= x x)))(assert (not (= y y)))(check-sat)";
    let retained = cold_encode_script(script);
    let nonretained = nonretained_checked_answer(script);
    assert_same_answer(retained, nonretained, SolveResult::Unsat);
}

#[test]
fn session_repeat_check_stays_unsat() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (not (= x x)))(assert (not (not (= x x))))(check-sat)(check-sat)";
    let statuses = session_check_statuses(script);
    assert_eq!(statuses.len(), 2);
    assert!(matches!(statuses[0], crate::session::CheckStatus::Unsat));
    assert!(matches!(statuses[1], crate::session::CheckStatus::Unsat));
    assert_same_answer(
        status_answer(statuses[1]),
        nonretained_checked_answer(
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(assert (not (= x x)))(assert (not (not (= x x))))(check-sat)"
        ),
        SolveResult::Unsat,
    );
}

#[test]
fn session_push_refuted_scope_pop_restores_satisfiable_outer() {
    let full = "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(declare-fun x () U)(assert (= a b))(push 1)(assert (not (= x x)))(assert (= a b))(check-sat)(pop 1)(check-sat)";
    let statuses = session_check_statuses(full);
    assert_eq!(statuses.len(), 2);
    assert!(matches!(statuses[0], crate::session::CheckStatus::Unsat));
    assert!(matches!(statuses[1], crate::session::CheckStatus::Sat));
    assert_same_answer(
        status_answer(statuses[1]),
        nonretained_checked_answer(
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(assert (= a b))(check-sat)"
        ),
        SolveResult::Sat,
    );
}

#[test]
fn session_push_refuted_scope_pop_restores_unsatisfiable_outer() {
    let full = "(set-logic QF_UF)(declare-sort U 0)(declare-fun c () U)(declare-fun x () U)(assert (not (= c c)))(push 1)(assert (not (= x x)))(assert (not (= c c)))(check-sat)(pop 1)(check-sat)";
    let statuses = session_check_statuses(full);
    assert_eq!(statuses.len(), 2);
    assert!(matches!(statuses[0], crate::session::CheckStatus::Unsat));
    assert!(matches!(statuses[1], crate::session::CheckStatus::Unsat));
    assert_same_answer(
        status_answer(statuses[1]),
        nonretained_checked_answer(
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun c () U)(assert (not (= c c)))(check-sat)"
        ),
        SolveResult::Unsat,
    );
}

#[test]
fn session_depth0_refuting_later_assertion_stays_unsat() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(declare-fun y () U)(assert (not (= x x)))(check-sat)(assert (not (= y y)))(check-sat)";
    let statuses = session_check_statuses(script);
    assert_eq!(statuses.len(), 2);
    assert!(matches!(statuses[0], crate::session::CheckStatus::Unsat));
    assert!(matches!(statuses[1], crate::session::CheckStatus::Unsat));
    assert_same_answer(
        status_answer(statuses[1]),
        nonretained_checked_answer(
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun x () U)(declare-fun y () U)(assert (not (= x x)))(assert (not (= y y)))(check-sat)"
        ),
        SolveResult::Unsat,
    );
}

#[test]
fn session_push_pop_assert_answers_match_checked_encoding() {
    let vars = ["a", "b", "c", "d"];
    let header = "(set-logic QF_UF)(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(declare-fun c () U)(declare-fun d () U)";
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize
    };
    let mut checks_total = 0usize;
    let mut certificate_failures = 0usize;
    let mut mismatches: Vec<String> = Vec::new();
    for seq in 0..200 {
        let mut depth = 0usize;
        let mut levels: Vec<Vec<String>> = vec![Vec::new()];
        let mut body: Vec<String> = Vec::new();
        let mut baselines: Vec<String> = Vec::new();
        for _ in 0..(8 + next() % 16) {
            let roll = next() % 6;
            match roll {
                0 if depth < 3 => {
                    depth += 1;
                    levels.push(Vec::new());
                    body.push("(push 1)".into());
                }
                1 if depth > 0 => {
                    depth -= 1;
                    levels.pop().unwrap();
                    body.push("(pop 1)".into());
                }
                2 => {
                    let v = vars[next() % vars.len()];
                    let a = format!("(assert (not (= {v} {v})))");
                    levels[depth].push(a.clone());
                    body.push(a);
                }
                3 => {
                    let v = vars[next() % vars.len()];
                    let a = format!("(assert (= {v} {v}))");
                    levels[depth].push(a.clone());
                    body.push(a);
                }
                4 => {
                    let i = next() % vars.len();
                    let j = (i + 1 + next() % (vars.len() - 1)) % vars.len();
                    let a = format!("(assert (= {} {}))", vars[i], vars[j]);
                    levels[depth].push(a.clone());
                    body.push(a);
                }
                _ => {
                    let i = next() % vars.len();
                    let j = (i + 1 + next() % (vars.len() - 1)) % vars.len();
                    let a = format!("(assert (not (= {} {})))", vars[i], vars[j]);
                    levels[depth].push(a.clone());
                    body.push(a);
                }
            }
            body.push("(check-sat)".into());
            let active: Vec<String> = levels[..=depth].iter().flatten().cloned().collect();
            baselines.push(format!("{header}\n{}\n(check-sat)", active.join("\n")));
        }
        while depth > 0 {
            depth -= 1;
            levels.pop().unwrap();
            body.push("(pop 1)".into());
        }
        let full = format!("{header}\n{}", body.join("\n"));
        let statuses = session_check_statuses(&full);
        assert_eq!(statuses.len(), baselines.len(), "seq {seq} check count");
        for (k, status) in statuses.iter().enumerate() {
            checks_total += 1;
            if matches!(
                status,
                crate::session::CheckStatus::Unknown(
                    crate::session::UnknownReason::CertificateRejected
                )
            ) {
                certificate_failures += 1;
                mismatches.push(format!("seq {seq} check {k}: certificate rejected"));
                continue;
            }
            let retained = status_answer(*status);
            let baseline = nonretained_checked_answer(&baselines[k]);
            match (retained, baseline) {
                (Ok(r), Ok(b)) if r == b => {}
                (r, b) => {
                    mismatches.push(format!(
                        "seq {seq} check {k}: retained {r:?} vs nonretained {b:?} [{}]",
                        baselines[k]
                    ));
                }
            }
        }
    }
    assert_eq!(
        certificate_failures, 0,
        "certificate failures: {certificate_failures}"
    );
    assert!(
        mismatches.is_empty(),
        "mismatches: {}",
        mismatches
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("; ")
    );
    eprintln!(
        "session differential sequences=200 checks={checks_total} cert_failures={certificate_failures} mismatches={}",
        mismatches.len()
    );
}
