use super::*;
use crate::reader::{FormReader, ReadOutcome};

struct NativeShadow {
    route: Option<ScriptRoute>,
    source: crate::query::QuerySnapshot,
}

fn bit_vector_shadow(text: &str) -> NativeShadow {
    let mut reader = FormReader::new("native-prefix");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut native =
        crate::session::Session::try_with_config(crate::query::SessionConfig::default()).unwrap();
    let mut route = None;
    let mut start = true;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        assert!(serve(
            &mut route,
            form,
            start,
            ProofMode::Disabled,
            &CheckLimits::default()
        )
        .is_none());
        let outcome =
            crate::command::execute(&mut native, form.to_sexpr(), CheckLimits::default()).unwrap();
        if let crate::command::CommandOutcomeKind::Request(
            crate::command::CommandRequest::SetLogic(logic),
        ) = outcome.kind
        {
            native = crate::session::Session::try_with_config(crate::query::SessionConfig {
                logic,
                ..crate::query::SessionConfig::default()
            })
            .unwrap();
        }
        native_accepted(&mut route, form, true);
        start = false;
    }
    NativeShadow {
        route,
        source: native.prepare_query(&[], CheckLimits::default()).unwrap(),
    }
}

fn refute_native_prefix(
    shadow: &mut NativeShadow,
    limits: &CheckLimits,
    elapsed: std::time::Duration,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> bool {
    super::refute_native_prefix(
        &mut shadow.route,
        Some(&shadow.source),
        limits,
        elapsed,
        runtime,
    )
}

#[test]
fn native_bit_vector_prefixes_publish_only_checked_refutations() {
    use std::time::Duration;
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        for (body, expected) in [
            (
                "(declare-fun f (S) (_ BitVec 2))(assert (= (f s) #b01))(assert (= (f s) #b10))",
                true,
            ),
            (
                "(declare-fun f (S) Bool)(assert (f s))(assert (not (f s)))",
                true,
            ),
            ("(assert (distinct s s))", true),
            (
                "(declare-fun f (S) (_ BitVec 2))(assert (= (f s) #b01))",
                false,
            ),
        ] {
            let mut route = bit_vector_shadow(&format!(
                "(set-logic {logic})(declare-sort S 0)(declare-const s S){body}"
            ));
            assert_eq!(
                refute_native_prefix(&mut route, &CheckLimits::default(), Duration::ZERO, None),
                expected,
                "{logic}: {body}"
            );
            assert!(!super::refute_native_prefix(
                &mut route.route,
                None,
                &CheckLimits::default(),
                Duration::ZERO,
                None
            ));
        }
    }
    let mut arrays = bit_vector_shadow("(set-logic QF_AUFBV)(declare-sort S 0)(declare-fun memory (S) (Array (_ BitVec 2) (_ BitVec 2)))(assert false)");
    assert!(needs_native_refutation(&arrays.route, &arrays.source));
    assert!(refute_native_prefix(
        &mut arrays,
        &CheckLimits::default(),
        Duration::ZERO,
        None
    ));
    assert!(!super::refute_native_prefix(
        &mut None,
        None,
        &CheckLimits::default(),
        Duration::ZERO,
        None
    ));
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(ufla::Driver::new("QF_UFLIA")
        .unwrap()
        .refute(&arrays.source, &control)
        .is_none());
    assert!(arithmetic::Driver::new("LIA")
        .unwrap()
        .refute(&arrays.source, &control)
        .is_none());
    let mut plain = bit_vector_shadow(
        "(set-logic QF_AUFBV)(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))(assert false)",
    );
    assert!(!needs_native_refutation(&plain.route, &plain.source));
    assert!(!refute_native_prefix(
        &mut plain,
        &CheckLimits::default(),
        Duration::ZERO,
        None
    ));
}

#[test]
fn native_bit_vector_prefixes_keep_the_remaining_timeout_and_cancellation() {
    use std::time::Duration;
    let script = "(set-logic QF_UFBV)(declare-sort S 0)(declare-const s S)(assert (distinct s s))";
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(5)),
        cancellation: None,
    };
    for (elapsed, expected) in [
        (Duration::from_secs(1), true),
        (Duration::from_secs(5), false),
        (Duration::from_secs(6), false),
    ] {
        assert_eq!(
            refute_native_prefix(&mut bit_vector_shadow(script), &limits, elapsed, None),
            expected
        );
    }
    assert!(refute_native_prefix(
        &mut bit_vector_shadow(script),
        &CheckLimits::default(),
        Duration::MAX,
        None
    ));
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    assert!(!refute_native_prefix(
        &mut bit_vector_shadow(script),
        &CheckLimits {
            timeout: None,
            cancellation: Some(cancellation)
        },
        Duration::ZERO,
        None
    ));
}

#[test]
fn native_bit_vector_prefixes_disable_refutation_after_native_rejection() {
    let mut route = bit_vector_shadow(
        "(set-logic QF_UFBV)(declare-sort S 0)(declare-const s S)(assert (distinct s s))",
    );
    let mut reader = FormReader::new("rejected");
    reader.feed(b"(assert #b0)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("assertion")
    };
    native_rejected(&mut route.route, form);
    assert!(!refute_native_prefix(
        &mut route,
        &CheckLimits::default(),
        std::time::Duration::ZERO,
        None
    ));
}

#[test]
fn native_bit_vector_prefixes_leave_proofs_cores_and_other_logics_to_their_routes() {
    let limits = CheckLimits::default();
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        let mut reader = FormReader::new("native-options");
        reader
            .feed(format!("(set-logic {logic})").as_bytes())
            .unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("logic")
        };
        for (proofs, cores) in [
            (ProofMode::Enabled, None),
            (ProofMode::Disabled, Some(&limits)),
        ] {
            let mut route = None;
            assert!(
                serve_with_core_limits(&mut route, form, true, proofs, &limits, None, cores)
                    .is_none()
            );
            assert!(route.is_none());
        }
    }
    let mut reader = FormReader::new("arithmetic-route");
    reader.feed(b"(set-logic QF_UFLIA)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("logic")
    };
    let mut route = None;
    assert_eq!(
        serve(&mut route, form, true, ProofMode::Disabled, &limits),
        Some(Reply::Success)
    );
    assert!(!super::refute_native_prefix(
        &mut route,
        None,
        &limits,
        std::time::Duration::ZERO,
        None
    ));
}

#[test]
fn mixed_function_names_never_become_indexed_operations() {
    for (name, sort, argument) in [
        ("(_ bv0 1)", "(_ BitVec 1)", "#b0"),
        ("(_ int2bv 1)", "Int", "0"),
        ("(_ extract 0 0)", "(_ BitVec 1)", "#b0"),
    ] {
        let script = format!("(set-logic QF_UFBVLIA)(declare-const i Int)(assert (= i 0))(declare-fun |{name}| ({sort}) (_ BitVec 1))(assert (= (|{name}| {argument}) #b1))(check-sat)");
        assert_eq!(
            replies(&script, ProofMode::Disabled).last(),
            Some(&Some(Reply::Status(CheckStatus::Sat))),
            "{script}"
        );
    }
}

#[test]
fn mixed_detection_distinguishes_quoted_functions_from_reserved_syntax() {
    for (source, expected) in [
        ("(assert (|let| 1 true))", true),
        ("(assert (|!| true 1))", true),
        ("(assert (|_| true 1))", true),
        ("(assert (let ((x 1)) (= x 1)))", true),
        ("(assert (! true :weight 1))", false),
        ("(assert ((_ int2bv 4) x))", true),
        ("(assert ((|_| int2bv 4) x))", false),
        ("(declare-const x |Int|)", true),
    ] {
        let mut reader = FormReader::new("mixed-syntax");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("form")
        };
        assert_eq!(mixed_syntax(form), expected, "{source}");
    }
}

#[test]
fn reserved_qualification_never_calls_a_quoted_function() {
    for (logic, sort) in [
        ("QF_UFLIA", "Int"),
        ("QF_AUFLIA", "Int"),
        ("QF_UFLRA", "Real"),
        ("QF_UFNIA", "Int"),
        ("UFLIA", "Int"),
    ] {
        for declaration in [
            format!("(declare-fun |as| ({sort} {sort}) {sort})"),
            format!("(define-fun |as| ((a {sort}) (b {sort})) {sort} (+ a b))"),
        ] {
            let script = format!("(set-logic {logic}){declaration}(declare-fun {sort} () {sort})(declare-fun x () {sort})(assert (distinct (as x {sort}) x))(check-sat)");
            let answers = replies(&script, ProofMode::Disabled);
            // Unsat by meaning ((as x S) is x). The head's source binding (BIND-UFLA-1B) reads no `as` qualification, so
            // the route may answer unknown; reading `as` as the quoted function could only show up as sat.
            assert!(
                matches!(
                    answers.last(),
                    Some(Some(Reply::Status(
                        CheckStatus::Unsat | CheckStatus::Unknown(_)
                    )))
                ),
                "{script}: {answers:?}"
            );
        }
        let script = format!("(set-logic {logic})(declare-fun x () {sort})(assert (= x 1))(assert (= (as x {sort}) 1))(check-sat)");
        assert_eq!(
            replies(&script, ProofMode::Disabled).last(),
            Some(&Some(Reply::Status(CheckStatus::Sat))),
            "{script}"
        );
    }
}

#[test]
fn fp_witness_expansion_keeps_quoted_reserved_functions() {
    for logic in ["FP", "BVFP", "FPLRA", "BVFPLRA"] {
        for name in ["exists", "forall", "let", "!"] {
            let script = format!("(set-logic {logic})(define-fun |{name}| ((a Bool) (b Bool)) Bool (and (not a) b))(assert (exists ((x Bool)) (and x (|{name}| false x))))(check-sat)");
            assert_eq!(
                replies(&script, ProofMode::Disabled).last(),
                Some(&Some(Reply::Status(CheckStatus::Sat))),
                "{script}"
            );
        }
    }
}

#[test]
fn quantified_array_nonlinear_models_use_the_existing_integer_search() {
    let answers = replies(
        "(set-logic ANIA)(declare-const x Int)(declare-const a (Array Int Int))\
         (assert (> x 0))(assert (= (select (store a x (* x x)) x) 4))\
         (assert (= (select a 2) 4))(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(answers.last(), Some(&Some(Reply::Status(CheckStatus::Sat))));
}

#[test]
fn quantified_array_ground_checks_respect_local_bindings() {
    for logic in ["ALIA", "ANIA"] {
        let answers = replies(
            &format!(
                "(set-logic {logic})(define-fun p () Bool (forall ((x Int)) false))\
                 (define-fun id ((p Bool)) Bool p)\
                 (assert (let ((p true)) p))(assert (id true))(check-sat)\
                 (push 1)(assert (let ((p true) (q p)) q))(check-sat)(pop 1)(check-sat)"
            ),
            ProofMode::Disabled,
        );
        let statuses: Vec<_> = answers
            .iter()
            .filter_map(|reply| match reply {
                Some(Reply::Status(status)) => Some(*status),
                _ => None,
            })
            .collect();
        assert_eq!(
            statuses,
            [
                CheckStatus::Sat,
                CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
                CheckStatus::Sat
            ],
            "{logic}"
        );
    }
}

#[test]
fn quantified_array_logics_scope_ground_checks() {
    for logic in ["ALIA", "ANIA"] {
        let answers = replies(
            &format!(
                "(set-logic {logic})(declare-const a (Array Int Int))\
                 (assert (= (select a 0) 3))(check-sat)\
                 (push 1)(assert (forall ((x Int)) false))(check-sat)\
                 (pop 1)(check-sat)(push 1)\
                 (assert (! (exists ((x Int)) false) :named q))(check-sat)\
                 (pop 1)(check-sat)"
            ),
            ProofMode::Disabled,
        );
        let statuses: Vec<_> = answers
            .iter()
            .filter_map(|reply| match reply {
                Some(Reply::Status(status)) => Some(*status),
                _ => None,
            })
            .collect();
        let unknown = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
        assert_eq!(
            statuses,
            [
                CheckStatus::Sat,
                unknown,
                CheckStatus::Sat,
                unknown,
                CheckStatus::Sat
            ],
            "{logic}"
        );
    }
}

#[test]
fn quantified_array_definitions_are_checked_when_called() {
    for logic in ["ALIA", "ANIA"] {
        let answers = replies(
            &format!(
                "(set-logic {logic})\
                 (define-fun p ((x Int)) Bool (forall ((y Int)) (= x y)))\
                 (define-fun q () Bool (p 0))(check-sat)\
                 (push 1)(assert q)(check-sat)(pop 1)(check-sat)\
                 (push 1)(assert (p 0))(check-sat)(pop 1)(check-sat)"
            ),
            ProofMode::Disabled,
        );
        let statuses: Vec<_> = answers
            .iter()
            .filter_map(|reply| match reply {
                Some(Reply::Status(status)) => Some(*status),
                _ => None,
            })
            .collect();
        let unknown = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
        assert_eq!(
            statuses,
            [
                CheckStatus::Sat,
                unknown,
                CheckStatus::Sat,
                unknown,
                CheckStatus::Sat
            ],
            "{logic}"
        );
    }
}

#[test]
fn quantified_array_ground_definitions_and_refutations_keep_the_existing_route() {
    for logic in ["ALIA", "ANIA"] {
        let answers = replies(
            &format!(
                "(set-logic {logic})(define-sort A () (Array Int Int))\
                 (declare-const a A)(declare-const x Int)\
                 (define-fun twice ((y Int)) Int (+ y y))\
                 (assert (= x 3))(check-sat)\
                 (push 1)(assert (= (select a 0) (twice x)))(check-sat)\
                 (assert (not (= (select a 0) 6)))(check-sat)(pop 1)(check-sat)"
            ),
            ProofMode::Disabled,
        );
        let statuses: Vec<_> = answers
            .iter()
            .filter_map(|reply| match reply {
                Some(Reply::Status(status)) => Some(*status),
                _ => None,
            })
            .collect();
        assert_eq!(
            statuses,
            [
                CheckStatus::Sat,
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat
            ],
            "{logic}"
        );
    }
}

#[test]
fn refused_declaration_makes_the_route_incomplete_after_reset_assertions() {
    let answers = replies("(set-logic QF_DT)(declare-const x Missing)(check-sat)(reset-assertions)(check-sat)(get-info :reason-unknown)", ProofMode::Disabled);
    let incomplete = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
    assert!(matches!(answers[1], Some(Reply::Refused(_))));
    assert_eq!(answers[2], Some(Reply::Status(incomplete)));
    assert_eq!(answers[3], Some(Reply::Success));
    assert_eq!(answers[4], Some(Reply::Status(incomplete)));
    assert_eq!(answers[5], Some(Reply::ReasonUnknown(Some(incomplete))));
}

#[test]
fn nonlinear_routes_scope_models() {
    for (logic, sort) in [("QF_NIA", "Int"), ("QF_NRA", "Real")] {
        let script = format!(
            "(set-logic {logic})(declare-const x {sort})(declare-const y {sort})\
             (assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))\
             (check-sat)(get-model)(push 1)(assert (= (* x y) 7))\
             (check-sat)(get-model)(pop 1)(check-sat)(get-model)"
        );
        let results = replies(&script, ProofMode::Disabled);
        assert_eq!(results[6], Some(Reply::Status(CheckStatus::Sat)));
        assert!(
            matches!(&results[7], Some(Reply::Model(text)) if text.contains("|x|") && !text.contains("|t"))
        );
        assert_eq!(results[10], Some(Reply::Status(CheckStatus::Unsat)));
        assert!(
            matches!(&results[11], Some(Reply::Refused(reason)) if reason.contains("no current sat model"))
        );
        assert_eq!(results[13], Some(Reply::Status(CheckStatus::Sat)));
        assert!(matches!(&results[14], Some(Reply::Model(_))));
    }
}

/// Serves every form of `script` on one route, from start mode, and returns the replies; `None`
/// marks a form left to the ordinary protocol.
fn replies(script: &str, proof_mode: ProofMode) -> Vec<Option<Reply>> {
    let mut reader = FormReader::new("route.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start_mode = true;
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = serve(
            &mut route,
            form,
            start_mode,
            proof_mode,
            &CheckLimits::default(),
        );
        if reply == Some(Reply::Success) {
            start_mode = false;
        }
        out.push(reply);
    }
    out
}

/// [`replies`] under `limits` for every form, with global declarations once the route is open.
fn replies_under(script: &str, limits: &CheckLimits, global: bool) -> Vec<Option<Reply>> {
    let mut reader = FormReader::new("route.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start_mode = true;
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = serve(&mut route, form, start_mode, ProofMode::Disabled, limits);
        if reply == Some(Reply::Success) && start_mode {
            start_mode = false;
            set_global_declarations(&mut route, global);
        }
        out.push(reply);
    }
    out
}

#[test]
fn an_expired_timeout_stops_checks_but_never_declarations_assertions_or_their_replay() {
    let expired = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    let stopped = Some(Reply::Status(CheckStatus::Unknown(UnknownReason::Stopped(
        crate::check_control::StopReason::TimedOut,
    ))));
    for (script, global) in [
        (
            "(set-logic QF_DT)(declare-datatype N ((z) (s (p N))))(declare-const x N)\
             (assert (= x (s z)))(check-sat)",
            false,
        ),
        (
            "(set-logic QF_DT)(declare-datatype C ((r) (g)))(declare-const c C)(reset-assertions)\
             (assert ((_ is r) c))(check-sat)",
            true,
        ),
    ] {
        let answers = replies_under(script, &expired, global);
        let (check, commands) = answers.split_last().unwrap();
        assert!(
            commands.iter().all(|reply| *reply == Some(Reply::Success)),
            "{script}: {answers:?}"
        );
        assert_eq!(*check, stopped, "{script}");
    }
}

/// A driver that keeps assertion levels and refuses a command once its control stops.
struct Polling;

impl ScriptDriver for Polling {
    fn command(&mut self, _: Node<'_>, control: &CheckControl) -> Result<(), String> {
        control.poll().map_err(|reason| format!("{reason:?}"))
    }

    fn push(&mut self, _: Option<usize>) -> Option<Result<(), String>> {
        Some(Ok(()))
    }

    fn pop(&mut self, _: Option<usize>) -> Option<Result<(), String>> {
        Some(Ok(()))
    }

    fn check(&mut self, _: Rc<CheckControl>) -> Result<Decision, String> {
        Ok(Decision::Sat)
    }
}

struct PollingModel;

impl ScriptDriver for PollingModel {
    fn command(&mut self, _: Node<'_>, control: &CheckControl) -> Result<(), String> {
        control.poll().map_err(|reason| format!("{reason:?}"))
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        control.poll().map_err(|reason| format!("{reason:?}"))?;
        Ok(Decision::Sat)
    }

    fn serves_models(&self) -> bool {
        true
    }

    fn has_model(&self) -> bool {
        true
    }

    fn model(&self, control: &CheckControl) -> Result<String, String> {
        control.poll().map_err(|reason| format!("{reason:?}"))?;
        Ok("(model)".into())
    }

    fn values(&self, terms: &[Node<'_>], control: &CheckControl) -> Result<Vec<String>, String> {
        control.poll().map_err(|reason| format!("{reason:?}"))?;
        Ok(terms.iter().map(|_| "true".into()).collect())
    }
}

fn model_requests_under(
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> Vec<Option<Reply>> {
    let mut route = Some(ScriptRoute {
        logic: "QF_DT".into(),
        driver: Box::new(PollingModel),
        last: None,
        state: RouteState::default(),
    });
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(check-sat)(get-model)(get-value (true false))")
        .unwrap();
    reader.finish();
    let ReadOutcome::Item(check) = reader.next_form().unwrap() else {
        panic!("check-sat");
    };
    assert_eq!(
        serve(
            &mut route,
            check,
            false,
            ProofMode::Disabled,
            &CheckLimits::default()
        ),
        Some(Reply::Status(CheckStatus::Sat))
    );
    let mut replies = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        replies.push(serve_with_runtime(
            &mut route,
            form,
            false,
            ProofMode::Disabled,
            limits,
            runtime.clone(),
        ));
    }
    replies
}

#[test]
fn model_requests_ignore_an_expired_check_timeout() {
    let expired = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    assert_eq!(
        model_requests_under(&expired, None),
        [
            Some(Reply::Model("(model)".into())),
            Some(Reply::Values(vec!["true".into(), "true".into()])),
        ]
    );
}

#[test]
fn model_requests_preserve_cancellation_with_an_expired_check_timeout() {
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: Some(cancellation),
    };
    assert_eq!(
        model_requests_under(&limits, None),
        [
            Some(Reply::Internal("Cancelled".into())),
            Some(Reply::Refused("QF_DT: Cancelled".into())),
        ]
    );
}

#[test]
fn model_requests_preserve_memory_stops_with_an_expired_check_timeout() {
    let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        || Ok(true),
    )
    .unwrap();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    assert_eq!(
        model_requests_under(&limits, Some(governor.resources())),
        [
            Some(Reply::Internal("ResourceExhausted(Memory)".into())),
            Some(Reply::Refused("QF_DT: ResourceExhausted(Memory)".into())),
        ]
    );
}

#[test]
fn datatype_model_requests_ignore_an_expired_check_timeout() {
    let script = "(set-logic QF_DT)(declare-datatype C ((r) (g)))(declare-const c C)\
                  (assert (= c r))(check-sat)(get-model)(get-value (c r))";
    let mut reader = FormReader::new("route.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start = true;
    let expired = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let limits = if reads_model(form) {
            expired.clone()
        } else {
            CheckLimits::default()
        };
        let reply = serve(&mut route, form, start, ProofMode::Disabled, &limits);
        match head(form).unwrap().0 {
            "check-sat" => assert_eq!(reply, Some(Reply::Status(CheckStatus::Sat))),
            "get-model" => assert!(matches!(reply, Some(Reply::Model(_)))),
            "get-value" => assert_eq!(reply, Some(Reply::Values(vec!["r".into(), "r".into()]))),
            _ => assert_eq!(reply, Some(Reply::Success)),
        }
        start = false;
    }
}

#[test]
fn an_expired_timeout_never_fails_the_replay_of_global_names_after_pop() {
    let expired = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    let mut route = Some(ScriptRoute {
        logic: "QF_DT".into(),
        driver: Box::new(Polling),
        last: None,
        state: RouteState {
            global_declarations: true,
            ..RouteState::default()
        },
    });
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(push 1)(assert (! true :named a))(pop 1)")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        assert_eq!(
            serve(&mut route, form, false, ProofMode::Disabled, &expired),
            Some(Reply::Success)
        );
    }
    assert!(route.unwrap().state.pending_names.is_empty());
}

#[test]
fn an_expired_timeout_never_fails_command_validation() {
    let expired = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    };
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) 9))")
        .unwrap();
    reader.finish();
    let mut route = None;
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("set-logic");
    };
    serve(&mut route, form, true, ProofMode::Disabled, &expired);
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        assert_eq!(validate_command(&route, form, &expired, None), Ok(()));
        serve(&mut route, form, false, ProofMode::Disabled, &expired);
    }
}

#[test]
fn integer_rewrite_disable_survives_scopes_and_reset_assertions() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let source =
            format!("(set-logic {logic})(push 1)(pop 1)(reset-assertions)(check-sat)(reset)");
        let mut reader = FormReader::new("rewrite-session");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut route = None;
        let mut start = true;
        let mut shared = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let command = head(form).unwrap().0;
            let reply = serve(
                &mut route,
                form,
                start,
                ProofMode::Disabled,
                &CheckLimits::default(),
            );
            if command == "reset" {
                assert_eq!(reply, None);
                assert!(route.is_none());
                assert_eq!(Rc::strong_count(shared.as_ref().unwrap()), 1);
            } else {
                let open = route.as_mut().unwrap();
                if command == "set-logic" {
                    shared = open.state.rewrite.clone();
                    shared.as_ref().unwrap().disable();
                }
                assert!(Rc::ptr_eq(
                    shared.as_ref().unwrap(),
                    open.state.rewrite.as_ref().unwrap()
                ));
                assert!(open.state.rewrite.as_ref().unwrap().disabled(), "{command}");
                if command == "check-sat" {
                    assert_eq!(reply, Some(Reply::Status(CheckStatus::Sat)));
                } else {
                    assert_eq!(reply, Some(Reply::Success));
                }
            }
            start = false;
        }
        let mut reader = FormReader::new("fresh-rewrite-session");
        reader
            .feed(format!("(set-logic {logic})").as_bytes())
            .unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            unreachable!()
        };
        assert_eq!(
            serve(
                &mut route,
                form,
                true,
                ProofMode::Disabled,
                &CheckLimits::default()
            ),
            Some(Reply::Success)
        );
        let fresh = route.unwrap().state.rewrite.unwrap();
        assert!(!fresh.disabled());
        assert!(!Rc::ptr_eq(shared.as_ref().unwrap(), &fresh));
    }
}

#[test]
fn integer_ite_search_uses_only_current_scoped_roots() {
    let answers: Vec<_> = replies(
        "(set-logic QF_LIA)(declare-const c Bool)\
         (assert (= (ite c 1 2) 1))(check-sat)\
         (push 1)(assert (not c))(check-sat)(pop 1)(check-sat)\
         (push 1)(assert (= (ite c 1 2) 2))(check-sat)(pop 1)(check-sat)",
        ProofMode::Disabled,
    )
    .into_iter()
    .filter_map(|reply| match reply {
        Some(Reply::Status(status)) => Some(status),
        _ => None,
    })
    .collect();
    assert_eq!(
        answers,
        [
            CheckStatus::Sat,
            CheckStatus::Unsat,
            CheckStatus::Sat,
            CheckStatus::Unsat,
            CheckStatus::Sat,
        ]
    );
}

#[test]
fn integer_ite_search_redeclares_a_popped_symbol_with_a_new_sort() {
    let answers = replies(
        "(set-logic QF_LIA)(declare-const b Bool)\
         (push 1)(declare-const c Bool)(assert (= (ite c 1 2) 1))(check-sat)(pop 1)\
         (declare-const c Int)(assert (= c (ite b 3 4)))\
         (assert (= (ite b 3 4) 4))(assert (= c 4))(check-sat)\
         (assert b)(check-sat)",
        ProofMode::Disabled,
    );
    let statuses: Vec<_> = answers
        .into_iter()
        .filter_map(|reply| match reply {
            Some(Reply::Status(status)) => Some(status),
            _ => None,
        })
        .collect();
    assert_eq!(
        statuses,
        [CheckStatus::Sat, CheckStatus::Sat, CheckStatus::Unsat]
    );
}

#[test]
fn integer_ite_search_keeps_global_declarations_but_not_popped_assertions() {
    let source = "(set-logic QF_LIA)(push 1)(declare-const c Bool)\
                  (assert (= (ite c 1 2) 1))(check-sat)(pop 1)\
                  (assert (= (ite c 1 2) 2))(check-sat)(assert c)(check-sat)\
                  (reset-assertions)(assert (= (ite c 1 2) 1))(check-sat)";
    let mut reader = FormReader::new("global-integer-ite");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start = true;
    let mut statuses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let command = head(form).unwrap().0;
        let answer = serve(
            &mut route,
            form,
            start,
            ProofMode::Disabled,
            &CheckLimits::default(),
        );
        if command == "set-logic" {
            assert_eq!(answer, Some(Reply::Success));
            set_global_declarations(&mut route, true);
        } else if let Some(Reply::Status(status)) = answer {
            statuses.push(status);
        } else {
            assert_eq!(answer, Some(Reply::Success), "{command}");
        }
        start = false;
    }
    assert_eq!(
        statuses,
        [
            CheckStatus::Sat,
            CheckStatus::Sat,
            CheckStatus::Unsat,
            CheckStatus::Sat
        ]
    );
}

#[test]
fn refused_integer_ite_assumption_does_not_change_the_live_assertions() {
    let answers = replies(
        "(set-logic QF_LIA)(declare-const c Bool)(assert (= (ite c 1 2) 1))\
         (check-sat)(check-sat-assuming ((not c)))(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(answers[3], Some(Reply::Status(CheckStatus::Sat)));
    assert!(matches!(answers[4], Some(Reply::Refused(_))));
    assert_eq!(answers[5], Some(Reply::Status(CheckStatus::Sat)));
}

#[test]
fn qualified_integer_ite_does_not_bypass_the_existing_source_binding() {
    let answers = replies(
        "(set-logic QF_LIA)(declare-const c Bool)\
         (assert (= (ite (as c Bool) 1 2) 1))(check-sat)",
        ProofMode::Disabled,
    );
    assert!(matches!(
        answers.last(),
        Some(Some(Reply::Status(CheckStatus::Unknown(_))))
    ));
}

#[test]
fn a_routed_logic_opens_the_route_and_answers() {
    let replies = replies(
        "(set-logic QF_DT)(declare-datatype N ((z) (s (p N))))(declare-const x N)(assert (= x (s z)))(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(
        replies,
        [
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Sat)),
        ]
    );
}

const COLORS: &str = "(set-logic QF_DT)(declare-datatype C ((r) (g)))(declare-const c C)";

fn refused(message: &str) -> Option<Reply> {
    Some(Reply::Refused(message.to_owned()))
}

#[test]
fn every_status_only_command_is_refused_by_name() {
    for command in [
        "check-sat-assuming",
        "push",
        "pop",
        "reset-assertions",
        "get-assignment",
        "get-assertions",
        "get-proof",
        "get-unsat-core",
        "get-unsat-assumptions",
    ] {
        let replies = replies(&format!("{COLORS}({command} 1)"), ProofMode::Disabled);
        assert_eq!(
            replies.last().unwrap(),
            &refused(&format!(
                "{command} is not available for QF_DT: this logic answers status only"
            )),
            "{command}"
        );
    }
}

#[test]
fn proof_mode_refuses_to_open_the_route() {
    let replies = replies("(set-logic QF_UFDT)(check-sat)", ProofMode::Enabled);
    assert_eq!(
        replies,
        [
            refused("QF_UFDT: proofs are not produced for this logic"),
            None
        ]
    );
}

#[test]
fn a_routed_set_logic_outside_start_mode_is_refused() {
    let mut reader = FormReader::new("route.smt2");
    reader.feed(b"(set-logic QF_DT)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form");
    };
    let mut route = None;
    assert_eq!(
        serve(
            &mut route,
            form,
            false,
            ProofMode::Disabled,
            &CheckLimits::default()
        ),
        refused("set-logic is a start-mode command")
    );
    assert!(route.is_none());
}

#[test]
fn other_logics_and_logic_independent_commands_stay_with_the_protocol() {
    assert_eq!(
        replies(
            "(set-logic QF_UF)(declare-const p Bool)",
            ProofMode::Disabled
        ),
        [None, None]
    );
    assert_eq!(
        replies(
            "(set-logic QF_DT)(set-option :print-success true)(echo \"a\")(get-info :name)(exit)",
            ProofMode::Disabled
        )[1..],
        [None, None, None, None]
    );
}

#[test]
fn reset_closes_the_route() {
    assert_eq!(
        replies(
            "(set-logic QF_DT)(reset)(declare-const p Bool)",
            ProofMode::Disabled
        ),
        [Some(Reply::Success), None, None]
    );
}

#[test]
#[cfg(not(feature = "certify"))]
fn arithmetic_routes_keep_usefulness_across_levels_and_reset_it_with_assertions() {
    for logic in ["QF_LIA", "QF_UFLIA"] {
        let script = format!(
            "(set-logic {logic})(declare-const x Int)(assert (>= x 0)){}\
             (push 1)(pop 1)(reset-assertions)(check-sat)(reset)",
            "(check-sat)".repeat(5)
        );
        let mut reader = FormReader::new("arithmetic-session");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        let mut route = None;
        let mut start = true;
        let mut checks = 0;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let (name, _) = head(form).unwrap();
            let reply = serve(
                &mut route,
                form,
                start,
                ProofMode::Disabled,
                &CheckLimits::default(),
            );
            start = false;
            if name == "reset" {
                assert!(route.is_none());
                continue;
            }
            if name == "check-sat" {
                checks += 1;
                assert_eq!(reply, Some(Reply::Status(CheckStatus::Sat)));
            }
            let open = route.as_ref().unwrap();
            let control = open
                .state
                .difference
                .as_ref()
                .unwrap()
                .begin(Rc::new(CheckControl::new(&CheckLimits::default())));
            if checks == 5 && matches!(name, "check-sat" | "push" | "pop") {
                assert!(!control.difference_search_enabled());
            }
            if name == "reset-assertions" {
                assert!(control.difference_search_enabled());
            }
        }
        assert_eq!(checks, 6);
    }
}

#[test]
fn reason_unknown_reports_the_last_check() {
    assert_eq!(
        replies(
            &format!("{COLORS}(get-info :reason-unknown)(check-sat)(get-info :reason-unknown)"),
            ProofMode::Disabled
        )[3..],
        [
            Some(Reply::ReasonUnknown(None)),
            Some(Reply::Status(CheckStatus::Sat)),
            Some(Reply::ReasonUnknown(Some(CheckStatus::Sat))),
        ]
    );
}

#[test]
fn a_stopped_check_is_unknown_and_a_failed_check_is_internal() {
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckLimits {
        timeout: None,
        cancellation: Some(token),
    };
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(format!("{COLORS}(assert ((_ is r) c))(check-sat)").as_bytes())
        .unwrap();
    reader.finish();
    let mut route = None;
    let mut last = None;
    let mut start_mode = true;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let is_check = matches!(head(form), Some(("check-sat", _)));
        let limits = if is_check {
            stopped.clone()
        } else {
            CheckLimits::default()
        };
        last = serve(&mut route, form, start_mode, ProofMode::Disabled, &limits);
        start_mode = false;
    }
    assert_eq!(
        last,
        Some(Reply::Status(CheckStatus::Unknown(UnknownReason::Stopped(
            crate::check_control::StopReason::Cancelled
        ))))
    );
    // Two value ids are fewer than the model needs: the translation for the independent
    // evaluation refuses the model.
    let replies = crate::certify::dt_eval::test_value_limit::with(2, || {
        replies(
            &format!("{COLORS}(assert ((_ is r) c))(check-sat)(get-info :reason-unknown)"),
            ProofMode::Disabled,
        )
    });
    assert!(
        matches!(&replies[4], Some(Reply::Internal(error)) if error == "ValueLimit"),
        "{replies:?}"
    );
    assert_eq!(replies[5], Some(Reply::ReasonUnknown(None)));
}

#[test]
fn the_driver_decides_by_the_status_and_the_unsat_evidence() {
    let run = |status, terminal| crate::engine::datatype::Run {
        status,
        model_evaluated: status == "sat",
        checked_steps: 0,
        proof: crate::engine::datatype::check::Receipt {
            terminal,
            ..Default::default()
        },
        reason: None,
        conflicts: 0,
    };
    assert_eq!(datatype::decision(&run("sat", false)), Ok(Decision::Sat));
    assert_eq!(datatype::decision(&run("unsat", true)), Ok(Decision::Unsat));
    assert_eq!(
        datatype::decision(&run("unsat", false)),
        Err("UNSAT without its checked terminal contradiction".into())
    );
    assert_eq!(
        datatype::decision(&run("unknown", false)),
        Ok(Decision::Unknown)
    );
    assert_eq!(
        datatype::decision(&run("error", false)),
        Err("datatype engine status error".into())
    );
}

#[test]
fn unsat_is_published_only_with_the_checked_terminal_contradiction() {
    let mut receipt = crate::engine::datatype::check::Receipt::default();
    assert!(!datatype::unsat_evidence(&receipt).satisfies(datatype::REQUIRED_UNSAT_EVIDENCE));
    receipt.terminal = true;
    assert!(datatype::unsat_evidence(&receipt).satisfies(datatype::REQUIRED_UNSAT_EVIDENCE));
    assert_eq!(
        replies(
            &format!("{COLORS}(assert ((_ is r) c))(assert ((_ is g) c))(check-sat)"),
            ProofMode::Disabled
        )[5],
        Some(Reply::Status(CheckStatus::Unsat))
    );
}

#[test]
fn a_logic_dependent_command_the_driver_does_not_read_is_refused() {
    for command in [
        "(define-sort D () C)",
        "(define-const k C r)",
        "(declare-codatatypes)",
    ] {
        let head = command[1..].split([' ', ')']).next().unwrap();
        assert_eq!(
            replies(&format!("{COLORS}{command}"), ProofMode::Disabled)[3],
            refused(&format!("{head} is not supported for QF_DT")),
            "{command}"
        );
    }
}

/// A driver whose every check gives `check`'s answer, cancelling the check first when `stop`.
struct Fixed {
    check: fn() -> Result<Decision, String>,
    stop: Option<crate::query::CancellationToken>,
}

struct CoreOnce {
    calls: Rc<std::cell::Cell<usize>>,
    answer: Option<Result<Vec<String>, String>>,
}

impl ScriptDriver for CoreOnce {
    fn command(&mut self, _: Node<'_>, _: &CheckControl) -> Result<(), String> {
        Ok(())
    }

    fn check(&mut self, _: Rc<CheckControl>) -> Result<Decision, String> {
        Ok(Decision::Unsat)
    }

    fn core(&mut self, _: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        self.calls.set(self.calls.get() + 1);
        self.answer.take()
    }
}

#[test]
fn prepared_route_cores_are_served_once_computed_and_retired_on_mutation() {
    for answer in [
        None,
        Some(Err("unavailable".into())),
        Some(Ok(vec!["a".into()])),
    ] {
        let calls = Rc::new(std::cell::Cell::new(0));
        let expected = if matches!(&answer, Some(Ok(_))) {
            CheckStatus::Unsat
        } else {
            CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
        };
        let mut route = Some(ScriptRoute {
            logic: "QF_DT".into(),
            driver: Box::new(CoreOnce {
                calls: calls.clone(),
                answer,
            }),
            last: Some(CheckStatus::Unsat),
            state: RouteState::default(),
        });
        assert_eq!(
            prepare_core(&mut route, &CheckLimits::default(), None),
            expected
        );
        let mut reader = FormReader::new("prepared-core.smt2");
        reader.feed(b"(get-unsat-core)(assert true)").unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("core request")
        };
        let reply = serve(
            &mut route,
            form,
            false,
            ProofMode::Disabled,
            &CheckLimits::default(),
        );
        assert_eq!(calls.get(), 1);
        assert_eq!(
            matches!(reply, Some(Reply::Core(_))),
            expected == CheckStatus::Unsat
        );
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("mutation")
        };
        serve(
            &mut route,
            form,
            false,
            ProofMode::Disabled,
            &CheckLimits::default(),
        );
        assert!(route.as_ref().unwrap().state.core.is_none());
    }
    assert_eq!(
        prepare_core(&mut None, &CheckLimits::default(), None),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
}

impl ScriptDriver for Fixed {
    fn command(&mut self, _: Node<'_>, _: &CheckControl) -> Result<(), String> {
        Ok(())
    }

    fn check(&mut self, _: Rc<CheckControl>) -> Result<Decision, String> {
        if let Some(token) = &self.stop {
            token.cancel();
        }
        (self.check)()
    }
}

/// The reply to one `check-sat` on a route whose last status was SAT, and the last status after.
fn fixed_check(
    check: fn() -> Result<Decision, String>,
    stop: bool,
) -> (Option<Reply>, Option<CheckStatus>) {
    let token = crate::query::CancellationToken::new();
    let limits = CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    };
    let mut route = Some(ScriptRoute {
        state: RouteState::default(),
        logic: "QF_DT".into(),
        driver: Box::new(Fixed {
            check,
            stop: stop.then_some(token),
        }),
        last: Some(CheckStatus::Sat),
    });
    let mut reader = FormReader::new("route.smt2");
    reader.feed(b"(check-sat)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form");
    };
    let reply = serve(&mut route, form, false, ProofMode::Disabled, &limits);
    (reply, route.unwrap().last)
}

#[test]
fn check_failures_are_unknown_only_when_the_check_was_stopped() {
    let cancelled = CheckStatus::Unknown(UnknownReason::Stopped(
        crate::check_control::StopReason::Cancelled,
    ));
    assert_eq!(
        fixed_check(|| Err("stopped inside".into()), true),
        (Some(Reply::Status(cancelled)), Some(cancelled))
    );
    assert_eq!(
        fixed_check(|| Err("broken".into()), false),
        (Some(Reply::Internal("broken".into())), None)
    );
    let incomplete = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
    assert_eq!(
        fixed_check(|| Ok(Decision::Unknown), false),
        (Some(Reply::Status(incomplete)), Some(incomplete))
    );
    assert_eq!(
        fixed_check(|| Ok(Decision::Unknown), true),
        (Some(Reply::Status(cancelled)), Some(cancelled))
    );
    assert_eq!(
        fixed_check(|| Ok(Decision::Unsat), false),
        (
            Some(Reply::Status(CheckStatus::Unsat)),
            Some(CheckStatus::Unsat)
        )
    );
}

#[test]
fn a_command_the_driver_refuses_is_refused_with_the_logic() {
    let replies = replies(
        "(set-logic QF_DT)(declare-const i Int)(declare-datatype C ((r)))",
        ProofMode::Disabled,
    );
    assert!(
        matches!(&replies[1], Some(Reply::Refused(message)) if message.starts_with("QF_DT: ")),
        "{replies:?}"
    );
    assert_eq!(replies[2], Some(Reply::Success));
}

#[test]
fn the_route_takes_only_a_routed_set_logic_until_it_opens() {
    let open = Some(ScriptRoute {
        state: RouteState::default(),
        logic: "QF_UFDT".into(),
        driver: driver("QF_UFDT").unwrap(),
        last: None,
    });
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(set-logic QF_UF)(declare-const p Bool)(set-logic QF_UFDT)(assert p)")
        .unwrap();
    reader.finish();
    let (mut closed_takes, mut open_takes) = (Vec::new(), Vec::new());
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        closed_takes.push(takes(&None, form));
        open_takes.push(takes(&open, form));
    }
    assert_eq!(closed_takes, [false, false, true, false]);
    assert_eq!(open_takes, [true, true, true, true]);
}

#[test]
fn a_string_route_retains_a_checked_pin_refutation_after_later_assertions() {
    let replies = replies(
        "(set-logic QF_S)(declare-const x String)(assert (= x \"ab\"))(check-sat)(assert (str.in_re x (str.to_re \"b\")))(check-sat)(assert (= (str.to_int x) 2))(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(
        replies,
        [
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Sat)),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Unsat)),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Unsat)),
        ]
    );
}

#[test]
fn a_string_kernel_error_is_internal_never_a_status() {
    use crate::engine::strings::{ScriptAnswer, UnknownWhy};
    assert_eq!(string::decision(Ok(ScriptAnswer::Sat)), Ok(Decision::Sat));
    assert_eq!(
        string::decision(Ok(ScriptAnswer::Unsat)),
        Ok(Decision::Unsat)
    );
    assert_eq!(
        string::decision(Ok(ScriptAnswer::Unknown(UnknownWhy::Vetoed(String::new())))),
        Ok(Decision::Unknown)
    );
    assert_eq!(
        string::decision(Ok(ScriptAnswer::Stopped(
            crate::check_control::StopReason::Cancelled
        ))),
        Ok(Decision::Unknown)
    );
    assert!(string::decision(Err(crate::engine::nfa::NfaError::Stopped(
        crate::check_control::StopReason::Cancelled
    )))
    .is_err());
}

#[test]
fn the_runtime_memory_signal_stops_a_routed_check() {
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(set-logic QF_LIA)(declare-const x Int)(assert (>= x 0))(check-sat)")
        .unwrap();
    reader.finish();
    let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        || Ok(true),
    )
    .unwrap();
    let mut route = None;
    let (mut start_mode, mut last) = (true, None);
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        last = serve_with_runtime(
            &mut route,
            form,
            start_mode,
            ProofMode::Disabled,
            &CheckLimits::default(),
            Some(governor.resources()),
        );
        start_mode = false;
    }
    assert_eq!(
        last,
        Some(Reply::Status(CheckStatus::Unknown(UnknownReason::Stopped(
            crate::check_control::StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Memory
            )
        ))))
    );
}

#[test]
fn the_runtime_memory_signal_stops_a_check_of_every_family() {
    for script in [
        "(set-logic QF_DT)(declare-datatype P ((a) (b)))(declare-const x P)(assert (= x a))(check-sat)",
        "(set-logic QF_S)(declare-const s String)(assert (= s \"ab\"))(check-sat)",
        "(set-logic QF_LRA)(declare-const x Real)(assert (>= x 0.5))(check-sat)",
    ] {
        for pressure in [false, true] {
            let mut reader = FormReader::new("route.smt2");
            reader.feed(script.as_bytes()).unwrap();
            reader.finish();
            let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
                crate::__runtime::AccountingScope::ProcessOnly,
                move || Ok(pressure),
            )
            .unwrap();
            let mut route = None;
            let (mut start_mode, mut last) = (true, None);
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                let runtime = matches!(head(form), Some(("check-sat", _)))
                    .then(|| governor.resources());
                last = serve_with_runtime(
                    &mut route,
                    form,
                    start_mode,
                    ProofMode::Disabled,
                    &CheckLimits::default(),
                    runtime,
                );
                start_mode = false;
            }
            let expected = if pressure {
                CheckStatus::Unknown(UnknownReason::Stopped(
                    crate::check_control::StopReason::ResourceExhausted(
                        crate::check_control::ResourceKind::Memory,
                    ),
                ))
            } else {
                CheckStatus::Sat
            };
            assert_eq!(last, Some(Reply::Status(expected)), "{script}");
        }
    }
}

const COUNTER: &str = "(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))";

#[test]
fn push_and_pop_scope_the_arithmetic_assertions() {
    let replies = replies(
        &format!("{COUNTER}(push 1)(assert (< x 0))(check-sat)(pop 1)(check-sat)"),
        ProofMode::Disabled,
    );
    assert_eq!(
        replies[3..],
        [
            Some(Reply::Success),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Unsat)),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Sat)),
        ]
    );
}

#[test]
fn a_check_reads_the_assertions_of_every_open_level() {
    let replies = replies(
        &format!("{COUNTER}(push 2)(assert (< x 5))(push 1)(assert (> x 3))(check-sat)(pop 1)(assert (> x 4))(check-sat)"),
        ProofMode::Disabled,
    );
    assert_eq!(replies[7], Some(Reply::Status(CheckStatus::Sat)));
    assert_eq!(replies[10], Some(Reply::Status(CheckStatus::Unsat)));
}

#[test]
fn a_declaration_does_not_survive_its_pop() {
    let popped = replies(
        "(set-logic QF_LIA)(push 1)(declare-const y Int)(pop 1)(assert (> y 0))(check-sat)",
        ProofMode::Disabled,
    );
    assert!(
        matches!(popped[5], Some(Reply::Status(CheckStatus::Unknown(_)))),
        "{popped:?}"
    );
    let redeclared = replies(
        "(set-logic QF_LIA)(push 1)(declare-const y Int)(pop 1)(declare-const y Bool)(assert y)(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(redeclared[6], Some(Reply::Status(CheckStatus::Sat)));
}

#[test]
fn popping_more_levels_than_are_open_is_refused_and_closes_none() {
    let replies = replies(
        &format!("{COUNTER}(push 1)(assert (< x 0))(pop 2)(push)(check-sat)"),
        ProofMode::Disabled,
    );
    assert!(
        matches!(&replies[5], Some(Reply::Refused(message)) if message == "QF_LIA: pop 2 with 1 levels open"),
        "{replies:?}"
    );
    assert!(
        matches!(&replies[6], Some(Reply::Refused(message)) if message == "QF_LIA: push needs a numeral"),
        "{replies:?}"
    );
    assert_eq!(replies[7], Some(Reply::Status(CheckStatus::Unsat)));
}

#[test]
fn get_model_prints_the_values_the_originals_were_evaluated_true_on() {
    for (logic, declarations, assertions, model) in [
        (
            "QF_LIA",
            "(declare-const x Int)(declare-const |y z| Int)(declare-const b Bool)",
            "(assert (= x (- 3)))(assert (= (+ |y z| x) 4))(assert b)",
            "(\n  (define-fun |x| () Int (- 3))\n  (define-fun |y z| () Int 7)\n  (define-fun |b| () Bool true)\n)",
        ),
        (
            "QF_IDL",
            "(declare-const x Int)(declare-const |y z| Int)",
            "(assert (= (- x |y z|) (- 2)))(assert (= |y z| 5))",
            "(\n  (define-fun |x| () Int 3)\n  (define-fun |y z| () Int 5)\n)",
        ),
        (
            "QF_LRA",
            "(declare-const x Real)(declare-const |y z| Real)",
            "(assert (= (* 3 x) (- 1)))(assert (= |y z| 2.5))",
            "(\n  (define-fun |x| () Real (- (/ 1.0 3.0)))\n  (define-fun |y z| () Real (/ 5.0 2.0))\n)",
        ),
        (
            "QF_RDL",
            "(declare-const x Real)(declare-const |y z| Real)",
            "(assert (= (- x |y z|) 2))(assert (= |y z| (- 7)))",
            "(\n  (define-fun |x| () Real (- 5.0))\n  (define-fun |y z| () Real (- 7.0))\n)",
        ),
    ] {
        let replies = replies(
            &format!(
                "(set-logic {logic}){declarations}{assertions}(check-sat)(get-model)(get-value (x |y z|))"
            ),
            ProofMode::Disabled,
        );
        let values = match logic {
            "QF_LIA" => ["(- 3)", "7"],
            "QF_IDL" => ["3", "5"],
            "QF_LRA" => ["(- (/ 1.0 3.0))", "(/ 5.0 2.0)"],
            _ => ["(- 5.0)", "(- 7.0)"],
        };
        assert_eq!(
            replies[replies.len() - 3..],
            [
                Some(Reply::Status(CheckStatus::Sat)),
                Some(Reply::Model(model.to_owned())),
                Some(Reply::Values(values.map(str::to_owned).to_vec())),
            ],
            "{logic}"
        );
    }
}

#[test]
fn a_model_is_read_only_while_its_sat_check_stands() {
    let replies = replies(
        &format!(
            "{COUNTER}(get-model)(check-sat)(get-value (y))(get-value ((+ x 1)))(assert (< x 5))(get-model)(check-sat)(push 1)(get-model)(check-sat)(pop 1)(get-value (x))(assert (< x 0))(check-sat)(get-model)"
        ),
        ProofMode::Disabled,
    );
    let none = || refused("no current sat model");
    assert_eq!(
        replies[3..],
        [
            none(),
            Some(Reply::Status(CheckStatus::Sat)),
            refused("QF_LIA: y is not a constant of the model"),
            refused("QF_LIA: get-value reads constants of the model only"),
            Some(Reply::Success),
            none(),
            Some(Reply::Status(CheckStatus::Sat)),
            Some(Reply::Success),
            none(),
            Some(Reply::Status(CheckStatus::Sat)),
            Some(Reply::Success),
            none(),
            Some(Reply::Success),
            Some(Reply::Status(CheckStatus::Unsat)),
            none(),
        ]
    );
}

#[test]
fn no_model_is_printed_after_unknown() {
    let replies = replies(
        "(set-logic QF_LIA)(declare-const x Int)(assert (> x 0))(check-sat)(push 1)(declare-const z Int)(pop 1)(assert (> z 0))(check-sat)(get-model)(get-value (x))",
        ProofMode::Disabled,
    );
    assert_eq!(
        replies[replies.len() - 3..],
        [
            Some(Reply::Status(CheckStatus::Unknown(
                UnknownReason::IncompleteReasoning
            ))),
            refused("no current sat model"),
            refused("no current sat model"),
        ]
    );
}

#[test]
fn a_check_stopped_after_a_sat_leaves_no_model_to_print() {
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckLimits {
        timeout: None,
        cancellation: Some(token),
    };
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(format!("{COUNTER}(check-sat)(check-sat)(get-model)(get-value (x))").as_bytes())
        .unwrap();
    reader.finish();
    let mut route = None;
    let mut start_mode = true;
    let mut checks = 0;
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let is_check = matches!(head(form), Some(("check-sat", _)));
        checks += usize::from(is_check);
        let limits = if is_check && checks == 2 {
            stopped.clone()
        } else {
            CheckLimits::default()
        };
        out.push(serve(
            &mut route,
            form,
            start_mode,
            ProofMode::Disabled,
            &limits,
        ));
        start_mode = false;
    }
    assert_eq!(
        out[out.len() - 4..],
        [
            Some(Reply::Status(CheckStatus::Sat)),
            Some(Reply::Status(CheckStatus::Unknown(UnknownReason::Stopped(
                crate::check_control::StopReason::Cancelled
            )))),
            refused("no current sat model"),
            refused("no current sat model"),
        ]
    );
}

#[test]
fn the_arithmetic_driver_drops_its_model_at_a_check_without_sat() {
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(declare-const x Int)(assert (> x 0))")
        .unwrap();
    reader.finish();
    let mut driver = arithmetic::Driver::new("QF_LIA").unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    let open = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(driver.check(open), Ok(Decision::Sat));
    assert!(driver.has_model());
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    }));
    assert_eq!(driver.check(stopped), Ok(Decision::Unknown));
    assert!(!driver.has_model());
}

/// A driver whose model never lapses and whose checks answer `unknown`: the route alone must
/// withhold the model.
struct Lasting;

impl ScriptDriver for Lasting {
    fn command(&mut self, _: Node<'_>, _: &CheckControl) -> Result<(), String> {
        Ok(())
    }

    fn check(&mut self, _: Rc<CheckControl>) -> Result<Decision, String> {
        Ok(Decision::Unknown)
    }

    fn serves_models(&self) -> bool {
        true
    }

    fn has_model(&self) -> bool {
        true
    }

    fn model(&self, _: &CheckControl) -> Result<String, String> {
        Ok("()".into())
    }
}

#[test]
fn the_route_reads_a_model_only_after_a_sat_status() {
    let mut route = Some(ScriptRoute {
        state: RouteState::default(),
        logic: "QF_LIA".into(),
        driver: Box::new(Lasting),
        last: Some(CheckStatus::Sat),
    });
    let mut reader = FormReader::new("route.smt2");
    reader.feed(b"(get-model)(check-sat)(get-model)").unwrap();
    reader.finish();
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        out.push(serve(
            &mut route,
            form,
            false,
            ProofMode::Disabled,
            &CheckLimits::default(),
        ));
    }
    assert_eq!(
        out,
        [
            Some(Reply::Model("()".into())),
            Some(Reply::Status(CheckStatus::Unknown(
                UnknownReason::IncompleteReasoning
            ))),
            refused("no current sat model"),
        ]
    );
}

#[test]
fn a_sat_check_answers_get_model_and_get_value_from_its_model() {
    let replies = replies(
        &format!("{COLORS}(assert ((_ is g) c))(check-sat)(get-model)(get-value (c (ite ((_ is r) c) g r)))"),
        ProofMode::Disabled,
    );
    assert_eq!(
        replies[replies.len() - 3],
        Some(Reply::Status(CheckStatus::Sat))
    );
    assert_eq!(
        replies[replies.len() - 2],
        Some(Reply::Model("(\n  (define-fun c () C g)\n)".into()))
    );
    assert_eq!(
        replies[replies.len() - 1],
        Some(Reply::Values(vec!["g".into(), "r".into()]))
    );
}

#[test]
fn the_model_is_read_only_while_its_sat_check_stands() {
    for (label, body) in [
        ("before a check", "(assert ((_ is g) c))"),
        (
            "after unsat",
            "(assert ((_ is g) c))(assert ((_ is r) c))(check-sat)",
        ),
        (
            "after a later assertion",
            "(assert ((_ is g) c))(check-sat)(assert ((_ is g) c))",
        ),
    ] {
        for request in ["(get-model)", "(get-value (c))"] {
            let replies = replies(&format!("{COLORS}{body}{request}"), ProofMode::Disabled);
            assert_eq!(
                replies.last().unwrap(),
                &refused("no current sat model"),
                "{label} {request}"
            );
        }
    }
}

#[test]
fn get_value_needs_a_list_of_terms_the_script_declares() {
    let sat = format!("{COLORS}(assert ((_ is g) c))(check-sat)");
    let got = replies(&format!("{sat}(get-value ())"), ProofMode::Disabled);
    assert_eq!(
        got.last().unwrap(),
        &refused("get-value takes a non-empty list of terms")
    );
    let got = replies(&format!("{sat}(get-value (d))"), ProofMode::Disabled);
    assert!(
        matches!(got.last().unwrap(), Some(Reply::Refused(message)) if message.starts_with("QF_DT: ")),
        "{got:?}"
    );
}

/// A driver whose model always stands, so only the route's status decides whether it is read.
struct Standing(fn() -> Decision);

impl ScriptDriver for Standing {
    fn serves_models(&self) -> bool {
        true
    }

    fn command(&mut self, _: Node<'_>, _: &CheckControl) -> Result<(), String> {
        Ok(())
    }

    fn check(&mut self, _: Rc<CheckControl>) -> Result<Decision, String> {
        Ok((self.0)())
    }

    fn has_model(&self) -> bool {
        true
    }

    fn model(&self, _: &CheckControl) -> Result<String, String> {
        Ok("(model)".into())
    }
}

#[test]
fn a_model_is_read_only_after_a_sat_status() {
    let decisions: [fn() -> Decision; 3] =
        [|| Decision::Sat, || Decision::Unknown, || Decision::Unsat];
    let expected = [
        Some(Reply::Model("(model)".into())),
        refused("no current sat model"),
        refused("no current sat model"),
    ];
    for (decision, expected) in decisions.into_iter().zip(expected) {
        let mut route = Some(ScriptRoute {
            state: RouteState::default(),
            logic: "QF_DT".into(),
            driver: Box::new(Standing(decision)),
            last: None,
        });
        let mut reader = FormReader::new("route.smt2");
        reader.feed(b"(check-sat)(get-model)").unwrap();
        reader.finish();
        let mut replies = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            replies.push(serve(
                &mut route,
                form,
                false,
                ProofMode::Disabled,
                &CheckLimits::default(),
            ));
        }
        assert_eq!(replies[1], expected, "{replies:?}");
    }
}

/// Serves every form of `script` on one route of a run that serves named cores within `cores`,
/// from start mode, and returns the replies.
fn core_replies(script: &str, cores: &CheckLimits) -> Vec<Option<Reply>> {
    let mut reader = FormReader::new("route.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start_mode = true;
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = serve_with_core_limits(
            &mut route,
            form,
            start_mode,
            ProofMode::Disabled,
            &CheckLimits::default(),
            None,
            Some(cores),
        );
        if reply == Some(Reply::Success) {
            start_mode = false;
        }
        out.push(reply);
    }
    out
}

const NAT: &str =
    "(set-logic QF_DT)(declare-datatype N ((z) (s (p N))))(declare-const x N)(declare-const y N)";

fn core(names: &[&str]) -> Option<Reply> {
    Some(Reply::Core(
        names.iter().map(|&name| name.to_owned()).collect(),
    ))
}

#[cfg(feature = "certify")]
#[test]
fn a_nonoverlapping_equality_route_retains_its_checked_refutation() {
    let replies = replies(
        "(set-logic AUFDTNIRA)(assert false)(check-sat)",
        ProofMode::Disabled,
    );
    assert_eq!(
        replies.last(),
        Some(&Some(Reply::Status(CheckStatus::Unsat)))
    );
}

#[cfg(feature = "certify")]
#[test]
fn quantified_array_core_checks_keep_the_checked_equality_route() {
    for logic in ["ALIA", "ANIA"] {
        let replies = core_replies(
            &format!(
                "(set-logic {logic})(assert (! true :named spare))\
                 (assert (! false :named contradiction))(check-sat)(get-unsat-core)"
            ),
            &CheckLimits::default(),
        );
        assert_eq!(
            replies[3],
            Some(Reply::Status(CheckStatus::Unsat)),
            "{logic}"
        );
        assert_eq!(replies[4], core(&["contradiction"]), "{logic}");
    }
}

#[test]
fn a_named_core_keeps_only_the_names_the_contradiction_needs() {
    let replies = core_replies(
        &format!(
            "{NAT}(assert (! (= y (s x)) :named a))(assert (! (= x z) :named b))\
             (assert (! ((_ is s) y) :named c))(assert (! (= x (s z)) :named |d e|))\
             (check-sat)(get-unsat-core)"
        ),
        &CheckLimits::default(),
    );
    assert_eq!(replies[8], Some(Reply::Status(CheckStatus::Unsat)));
    assert_eq!(replies[9], core(&["b", "|d e|"]));
}

#[test]
fn the_walk_keeps_every_name_whose_removal_is_satisfiable() {
    // x is z, y is its successor, and y's predecessor is z's successor: each is needed.
    let replies = core_replies(
        &format!(
            "{NAT}(assert (! (= x z) :named a))(assert (! (= y y) :named b))\
             (assert (! (= y (s x)) :named c))(assert (! (= (p y) (s z)) :named d))\
             (check-sat)(get-unsat-core)"
        ),
        &CheckLimits::default(),
    );
    assert_eq!(replies[9], core(&["a", "c", "d"]));
}

#[test]
fn an_unnamed_assertion_is_kept_in_every_probe_and_left_out_of_the_names() {
    let replies = core_replies(
        &format!(
            "{NAT}(assert (= x z))(assert (! (= y y) :named a))(assert (! (= x (s z)) :named b))\
             (check-sat)(get-unsat-core)"
        ),
        &CheckLimits::default(),
    );
    assert_eq!(replies[8], core(&["b"]));
}

#[test]
fn a_core_is_served_only_for_the_current_unsat_check() {
    let replies = core_replies(
        &format!(
            "{NAT}(get-unsat-core)(assert (! (= x z) :named a))(check-sat)(get-unsat-core)\
             (assert (! (= x (s z)) :named b))(check-sat)(get-unsat-core)\
             (assert (! (= y y) :named c))(get-unsat-core)"
        ),
        &CheckLimits::default(),
    );
    assert_eq!(replies[4], refused("no current unsat check"));
    assert_eq!(replies[6], Some(Reply::Status(CheckStatus::Sat)));
    assert_eq!(replies[7], refused("no current unsat check"));
    assert_eq!(replies[10], core(&["a", "b"]));
    assert_eq!(
        replies[12],
        refused("the assertion stack changed since the check")
    );
}

#[test]
fn a_core_that_cannot_be_checked_in_its_budget_is_the_full_name_list() {
    let replies = core_replies(
        &format!(
            "{NAT}(assert (! (= y y) :named a))(assert (! (= x z) :named b))\
             (assert (! (= x (s z)) :named c))(check-sat)(get-unsat-core)"
        ),
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            cancellation: None,
        },
    );
    assert_eq!(replies[7], Some(Reply::Status(CheckStatus::Unsat)));
    assert_eq!(replies[8], core(&["a", "b", "c"]));
}

/// From a first core of every name, the probes drop the names no contradiction needs: removing
/// `a` and `b` together, or `a` alone, leaves a satisfiable script, and removing `b` leaves the
/// contradiction of `a`, `c` and `d`, whose own refutation is the next core.
#[test]
fn the_walk_shrinks_a_first_core_to_the_names_a_refutation_needs() {
    let mut reader = crate::reader::SExprReader::new("route.smt2");
    reader
        .feed(
            b"(declare-datatype N ((z) (s (p N))))(declare-const x N)(declare-const y N)\
              (assert (! (= x z) :named a))(assert (! (= x (s z)) :named b))\
              (assert (! (= y x) :named c))(assert (! (= y (s z)) :named d))\
              (assert (! (= y y) :named e))",
        )
        .unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    let named = datatype::named_assertions(&forms);
    let core = datatype::released(
        &forms,
        &named,
        vec![true; named.len()],
        0,
        &CheckLimits::default(),
    );
    assert_eq!(core, Some(vec![true, false, true, true, false]));
}

#[test]
fn the_first_core_is_the_assertions_the_checked_refutation_rests_on() {
    let solve = |text: &str| {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        crate::engine::datatype::solve_script_core(
            crate::engine::datatype::bridge::source(text).unwrap(),
            control,
            usize::MAX,
            &mut || false,
        )
        .unwrap()
    };
    let declarations = "(declare-datatype N ((z) (s (p N))))(declare-const x N)(declare-const y N)";
    let unsat = solve(&format!(
        "{declarations}(assert (= y (s x)))(assert (= x z))(assert (= y y))(assert (= x (s z)))"
    ));
    assert_eq!(unsat.run.status, "unsat");
    assert_eq!(unsat.core, Some(vec![1, 3]));
    let sat = solve(&format!("{declarations}(assert (= y (s x)))"));
    assert_eq!(sat.run.status, "sat");
    assert_eq!(sat.core, None);
}

#[test]
fn model_requests_follow_the_driver_capability() {
    for (logic, provides_models) in [
        ("QF_DT", true),
        ("QF_UFDT", true),
        ("QF_S", false),
        ("QF_SLIA", false),
        ("QF_SNIA", false),
    ] {
        let mut reader = FormReader::new("route.smt2");
        reader
            .feed(format!("(set-logic {logic})(get-model)(get-value (x))(echo \"x\")").as_bytes())
            .unwrap();
        reader.finish();
        let mut route = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let name = head(form).unwrap().0;
            assert_eq!(
                serves_models(&route) && reads_model(form),
                provides_models && MODEL.contains(&name),
                "{logic} {name}"
            );
            let reply = serve(
                &mut route,
                form,
                true,
                ProofMode::Disabled,
                &CheckLimits::default(),
            );
            if !provides_models && MODEL.contains(&name) {
                assert_eq!(
                    reply,
                    refused(&format!(
                        "{name} is not available for {logic}: this logic answers status only"
                    )),
                    "{logic} {name}"
                );
            }
        }
    }
}

#[test]
fn fp_route_vetoes_false_printed_model_and_recovers() {
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut driver = fp::Driver::default();
    let mut reader = FormReader::new("fp-test");
    reader
        .feed(b"(declare-const x Float32)(assert (fp.isZero x))")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    fp::PRINTED_MODEL.with(|fault| {
        *fault.borrow_mut() = Some("((define-fun x () (_ FloatingPoint 8 24) (_ +oo 8 24)))".into())
    });
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    assert!(driver.model(&control).unwrap().contains("define-fun"));
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let cancelled = std::rc::Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    }));
    assert_eq!(driver.check(cancelled).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
}

#[test]
fn quantified_fp_route_checks_the_printed_original_model() {
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut driver = fp::Driver::with_quantifiers(false);
    let mut reader = FormReader::new("quantified-fp-test");
    reader
        .feed(
            b"(declare-const x Float32)(assert (exists ((y Float32)) (and (fp.isZero y) (= x y))))",
        )
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    for model in [
        "()",
        "((define-fun x () (_ FloatingPoint 8 24) (_ +oo 8 24)))",
    ] {
        fp::PRINTED_MODEL.with(|fault| *fault.borrow_mut() = Some(model.into()));
        assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    assert!(!driver.model(&control).unwrap().contains("@fp-witness"));
}

#[test]
fn fp_array_route_vetoes_false_printed_model_and_recovers() {
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut driver = fp::Driver::default();
    let mut reader = FormReader::new("fp-array-test");
    reader.feed(b"(declare-const a (Array (_ BitVec 2) (_ BitVec 32)))(assert (= (select a #b01) #x3f800000))(assert (= ((_ to_fp 8 24) (select a #b01)) (fp #b0 #b01111111 #b00000000000000000000000)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    fp::PRINTED_MODEL.with(|fault| {
        *fault.borrow_mut() = Some("((define-fun a () (Array (_ BitVec 2) (_ BitVec 32)) ((as const (Array (_ BitVec 2) (_ BitVec 32))) #x00000000)))".into());
    });
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    assert!(driver.model(&control).unwrap().contains("(store"));
}

#[test]
fn fp_real_route_vetoes_false_printed_rational_and_recovers() {
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut driver = fp::Driver::with_reals();
    let mut reader = FormReader::new("fp-real-test");
    reader
        .feed(b"(declare-const x Real)(assert (= x (/ 1 3)))")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    fp::PRINTED_MODEL.with(|fault| {
        *fault.borrow_mut() = Some("((define-fun x () Real (/ 1.0 2.0)))".into());
    });
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Sat);
    assert!(driver.model(&control).unwrap().contains("(/ 1.0 3.0)"));
}

#[cfg(feature = "certify")]
#[test]
fn review_fixtures_preserve_satisfiable_originals_and_recheck_full_original_cores() {
    use crate::query::ProofMode;
    use crate::script_route::{serve_with_core_limits, Reply};
    use crate::session::CheckStatus;
    const FIXTURES: &[(&str, &str)] = &[
        (
            "A1",
            include_str!("../../tests/fixtures/equality-abstraction/A1-int-real-sorts.smt2"),
        ),
        (
            "A2a",
            include_str!("../../tests/fixtures/equality-abstraction/A2a-indexed-keys.smt2"),
        ),
        (
            "A2b",
            include_str!("../../tests/fixtures/equality-abstraction/A2b-nary-assoc.smt2"),
        ),
        (
            "A3a",
            include_str!("../../tests/fixtures/equality-abstraction/A3a-decimal-spelling.smt2"),
        ),
        (
            "A3b",
            include_str!("../../tests/fixtures/equality-abstraction/A3b-bv-literal-spelling.smt2"),
        ),
        (
            "A4",
            include_str!("../../tests/fixtures/equality-abstraction/A4-scopes-incremental.smt2"),
        ),
        (
            "A5",
            include_str!("../../tests/fixtures/equality-abstraction/A5-core-names.smt2"),
        ),
        (
            "A5b",
            include_str!("../../tests/fixtures/equality-abstraction/A5b-core-bc-only.smt2"),
        ),
        (
            "A6",
            include_str!("../../tests/fixtures/equality-abstraction/A6-named-term-def.smt2"),
        ),
        (
            "A7",
            include_str!("../../tests/fixtures/equality-abstraction/A7-match.smt2"),
        ),
        (
            "A8",
            include_str!("../../tests/fixtures/equality-abstraction/A8-binder-shadow.smt2"),
        ),
        (
            "A9",
            include_str!("../../tests/fixtures/equality-abstraction/A9-bool-sort-kept.smt2"),
        ),
    ];
    for (label, source) in FIXTURES {
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_millis(500)),
            ..CheckLimits::default()
        };
        let mut route = None;
        let mut answers = Vec::new();
        let mut cores = Vec::new();
        let mut reader = FormReader::new(*label);
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let answer = serve_with_core_limits(
                &mut route,
                form,
                true,
                ProofMode::Disabled,
                &limits,
                None,
                Some(&limits),
            );
            match answer {
                Some(Reply::Status(status)) => answers.push(status),
                Some(Reply::Core(names)) => cores.push(names),
                _ => {}
            }
        }
        assert_eq!(answers.len(), if *label == "A4" { 5 } else { 1 }, "{label}");
        for (index, answer) in answers.iter().enumerate() {
            if *label == "A5" || *label == "A4" && index == 3 {
                assert_eq!(*answer, CheckStatus::Unsat, "{label} query {index}");
            } else {
                assert_ne!(*answer, CheckStatus::Unsat, "{label} query {index}");
            }
        }
        if *label == "A5" {
            assert_eq!(cores, [vec!["a".to_owned(), "c".to_owned()]]);
        }
    }
}

#[path = "string_core_tests.rs"]
mod string_core;

#[test]
#[cfg(not(feature = "certify"))]
fn rewritten_integer_routes_rebuild_difference_atoms_after_pop() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let script = format!(
            "(set-logic {logic})(declare-const b Bool)\
             (declare-const x Int)(declare-const y Int)\
             (assert (= (ite b 1 2) 1))(assert (<= (- x y) 0))(check-sat)\
             (push 1)(assert (> (- x y) 0))(check-sat)(pop 1)(check-sat)\
             (push 1)(declare-const z Int)(assert (<= (- y z) 0))\
             (assert (<= (- z x) (- 1)))(check-sat)(pop 1)(check-sat)\
             (push 1)(assert (not b))(check-sat)(pop 1)(check-sat)"
        );
        let mut reader = FormReader::new("rewritten-integer-levels");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        let mut route = None;
        let mut start = true;
        let mut statuses = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let reply = serve(
                &mut route,
                form,
                start,
                ProofMode::Disabled,
                &CheckLimits::default(),
            );
            start = false;
            if matches!(head(form), Some(("check-sat", _))) {
                let Some(Reply::Status(status)) = reply else {
                    panic!("expected a status: {reply:?}");
                };
                statuses.push(status);
                let state = &route.as_ref().unwrap().state;
                assert!(state.difference.is_some());
                assert!(!state.rewrite.as_ref().unwrap().disabled());
            } else {
                assert_eq!(reply, Some(Reply::Success));
            }
        }
        assert_eq!(
            statuses,
            [
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat,
            ],
            "{logic}"
        );
    }
}
