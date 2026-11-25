use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(script: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn statuses(output: &Output) -> Vec<&str> {
    std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
        .collect()
}

#[test]
fn arithmetic_reset_removes_levels_and_local_definitions() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_NRA", "Real"),
        ("QF_LIA", "Int"),
        ("QF_NIA", "Int"),
    ] {
        let output = run(&format!("(set-logic {logic})(declare-const x {sort})(assert false)(push 2)(reset-assertions)(declare-const x {sort})(assert (= x 1))(check-sat)(pop 1)(check-sat)(get-info :reason-unknown)"));
        assert_eq!(statuses(&output), ["sat", "sat"], "{logic}: {output:?}");
        assert!(std::str::from_utf8(&output.stdout).unwrap().contains("pop"));
    }
}

#[test]
fn uf_arithmetic_reset_removes_assertions_and_local_definitions() {
    for logic in ["QF_UFLIA", "QF_UFIDL", "QF_AUFLIA", "QF_ALIA", "QF_UFLRA"] {
        let sort = if logic == "QF_UFLRA" { "Real" } else { "Int" };
        let output = run(&format!("(set-logic {logic})(declare-const x {sort})(assert false)(push 1)(reset-assertions)(declare-const x {sort})(assert (= x 1))(check-sat)"));
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(statuses(&output), ["sat"], "{logic}: {output:?}");
    }
}

#[test]
fn datatype_reset_removes_declarations_and_assertions() {
    let output = run("(set-logic QF_DT)(declare-datatype C ((r) (g)))(assert false)(reset-assertions)(declare-datatype C ((r) (g)))(declare-const c C)(assert (= c r))(check-sat)");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(statuses(&output), ["sat"]);
}

#[test]
fn string_reset_removes_declarations_and_assertions() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        let output = run(&format!("(set-logic {logic})(declare-const x String)(assert false)(reset-assertions)(declare-const x String)(assert (= x \"a\"))(check-sat)"));
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(statuses(&output), ["sat"], "{logic}: {output:?}");
    }
}

#[test]
fn global_declarations_and_definitions_survive_pop_and_reset() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_NRA", "Real"),
        ("QF_LIA", "Int"),
        ("QF_NIA", "Int"),
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        let output = run(&format!("(set-option :global-declarations true)(set-logic {logic})(push 1)(declare-const x {sort})(define-fun f () {sort} x)(assert false)(pop 1)(assert (= f 2))(check-sat)(reset-assertions)(assert (= f 3))(check-sat)(get-option :global-declarations)"));
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(statuses(&output), ["sat", "sat"], "{logic}: {output:?}");
        assert!(std::str::from_utf8(&output.stdout)
            .unwrap()
            .ends_with("true\n"));
    }
}

#[test]
fn global_declarations_survive_reset_in_datatype_and_string_routes() {
    for (logic, declarations, assertion) in [
        (
            "QF_DT",
            "(declare-datatype C ((r) (g)))(declare-const c C)",
            "(assert (= c r))",
        ),
        ("QF_S", "(declare-const x String)", "(assert (= x \"a\"))"),
    ] {
        let output = run(&format!("(set-option :global-declarations true)(set-logic {logic}){declarations}(assert false)(reset-assertions){assertion}(check-sat)"));
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(statuses(&output), ["sat"], "{logic}: {output:?}");
    }
}

#[test]
fn refused_state_changes_make_later_checks_incomplete_until_full_reset() {
    for prefix in [
        "(set-logic QF_AUFLIRA)(declare-const x Int)(assert false)",
        "(set-logic QF_DT)(declare-const x Missing)",
        "(set-logic QF_LRA)(define-fun-rec f () Real 1)",
        "(set-logic QF_S)(define-fun-rec f () String \"a\")",
        "(set-logic QF_UFLIA)(define-sort Bad () Missing)",
        "(set-logic QF_UF)(set-logic QF_AUFLIRA)",
    ] {
        let output = run(&format!("{prefix}(check-sat)(reset-assertions)(check-sat)(get-info :reason-unknown)(reset)(set-logic QF_UF)(check-sat)"));
        assert_eq!(
            statuses(&output),
            ["unknown", "unknown", "sat"],
            "{prefix}: {output:?}"
        );
        assert!(std::str::from_utf8(&output.stdout)
            .unwrap()
            .contains("(:reason-unknown incomplete)"));
    }
}

#[test]
fn reset_invalidates_models_and_cores_but_preserves_options_and_logic() {
    let output = run("(set-option :produce-models true)(set-option :print-success true)(set-logic QF_LRA)(declare-const x Real)(assert (= x 1))(check-sat)(reset-assertions)(get-model)(get-option :produce-models)(declare-const y Real)(assert (= y 2))(check-sat)(get-model)");
    assert_eq!(statuses(&output), ["sat", "sat"], "{output:?}");
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(text.contains("no current sat model"), "{text}");
    assert!(text.contains("true\n"), "{text}");
    assert!(text.contains("|y|"), "{text}");
}

#[test]
fn harmless_query_refusal_keeps_the_assertion_state_certain() {
    let output =
        run("(set-logic QF_DT)(declare-datatype C ((r) (g)))(assert false)(get-model)(check-sat)");
    assert_eq!(statuses(&output), ["unsat"]);
}

#[test]
fn global_option_is_start_mode_only_and_full_reset_restores_false() {
    let output = run("(set-option :global-declarations true)(set-logic QF_LRA)(set-option :global-declarations false)(get-option :global-declarations)(reset)(get-option :global-declarations)(set-logic QF_LRA)(declare-const x Real)(assert (= x 1))(check-sat)");
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(text.contains("start-mode"), "{text}");
    assert!(text.contains("true\nfalse\n"), "{text}");
    assert_eq!(statuses(&output), ["sat"]);
}

#[test]
fn global_named_definitions_survive_pop_and_reset_without_their_assertions() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_LIA", "Int"),
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
    ] {
        for removal in ["(pop 1)", "(reset-assertions)"] {
            let output = run(&format!("(set-option :global-declarations true)(set-logic {logic})(declare-const x {sort})(push 1)(assert (! (= x 1) :named n)){removal}(assert (not n))(assert (= x 2))(check-sat)"));
            assert!(output.status.success(), "{logic}, {removal}: {output:?}");
            let answer = if logic == "QF_LRA" { "unknown" } else { "sat" };
            assert_eq!(
                statuses(&output),
                [answer],
                "{logic}, {removal}: {output:?}"
            );
        }
    }
}

#[test]
fn uncertain_checks_refuse_stale_models_and_cores() {
    let output = run("(set-option :produce-models true)(set-logic QF_LRA)(declare-const x Real)(assert (= x 1))(check-sat)(define-fun-rec f () Real 2)(get-model)(check-sat)(get-info :reason-unknown)(get-model)(get-unsat-core)");
    assert_eq!(statuses(&output), ["sat", "unknown"], "{output:?}");
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(!text.contains("define-fun |x|"), "{text}");
    assert!(text.contains("(:reason-unknown incomplete)"), "{text}");
}

#[test]
fn reset_removes_named_core_receipts() {
    let output = run("(set-option :produce-unsat-cores true)(set-logic QF_LRA)(declare-const x Real)(assert (! (= x 1) :named a))(assert (! (= x 2) :named b))(check-sat)(reset-assertions)(get-unsat-core)(declare-const x Real)(assert (= x 3))(check-sat)");
    assert_eq!(statuses(&output), ["unsat", "sat"], "{output:?}");
    assert!(!std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .any(|line| line == "(a b)"));
}

#[test]
fn unsupported_native_global_mode_never_publishes_a_weakened_answer() {
    for logic in ["", "(set-logic QF_UF)"] {
        let output = run(&format!("(set-option :global-declarations true){logic}(declare-const p Bool)(assert false)(reset-assertions)(check-sat)(get-info :reason-unknown)"));
        assert_eq!(statuses(&output), ["unknown"], "{output:?}");
    }
}

#[test]
fn unsupported_native_logic_refuses_the_previous_model() {
    let output = run("(set-option :produce-models true)(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)(set-logic QF_AUFLIRA)(get-model)(check-sat)(get-info :reason-unknown)");
    assert_eq!(statuses(&output), ["sat", "unknown"], "{output:?}");
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(!text.contains("define-fun"), "{text}");
    assert!(text.contains("(:reason-unknown incomplete)"), "{text}");
}

#[test]
fn failed_full_reset_cannot_fall_back_to_an_empty_native_session() {
    for logic in ["QF_LRA", "QF_UFLIA", "QF_DT", "QF_S"] {
        let output = run(&format!(
            "(set-logic {logic})(assert false)(reset 1)(check-sat)(get-info :reason-unknown)"
        ));
        assert_eq!(statuses(&output), ["unknown"], "{logic}: {output:?}");
        assert!(std::str::from_utf8(&output.stdout)
            .unwrap()
            .contains("(:reason-unknown incomplete)"));
    }
}

#[test]
fn transactional_native_rejections_preserve_the_existing_session() {
    let output = run("(set-option :produce-models true)(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)(assert missing)(define-sort Bad () Missing)(get-model)(check-sat)");
    assert_eq!(statuses(&output), ["sat", "sat"], "{output:?}");
    assert!(std::str::from_utf8(&output.stdout)
        .unwrap()
        .contains("define-fun"));
}

#[test]
fn route_driver_refusal_latches_incomplete_without_the_cli() {
    use axiom_smt::query::{CheckLimits, ProofMode};
    use axiom_smt::reader::{FormReader, ReadOutcome};
    use axiom_smt::script_route::{serve, Reply};
    use axiom_smt::session::{CheckStatus, UnknownReason};
    let mut reader = FormReader::new("route.smt2");
    reader
        .feed(b"(set-logic QF_DT)(declare-const x Missing)(check-sat)(reset-assertions)(check-sat)")
        .unwrap();
    reader.finish();
    let mut route = None;
    let mut replies = Vec::new();
    let mut start = true;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = serve(
            &mut route,
            form,
            start,
            ProofMode::Disabled,
            &CheckLimits::default(),
        );
        if reply == Some(Reply::Success) {
            start = false;
        }
        replies.push(reply);
    }
    let incomplete = Some(Reply::Status(CheckStatus::Unknown(
        UnknownReason::IncompleteReasoning,
    )));
    assert_eq!(replies[2], incomplete);
    assert_eq!(replies[4], incomplete);
}

#[test]
fn unavailable_stack_operations_make_later_checks_incomplete() {
    for logic in ["QF_DT", "QF_UFDT", "QF_S", "QF_SLIA", "QF_SNIA"] {
        let output = run(&format!("(set-option :produce-models true)(set-logic {logic})(check-sat)(push 1)(get-model)(assert false)(pop 1)(check-sat)(check-sat-assuming ())(get-info :reason-unknown)(reset-assertions)(check-sat)"));
        assert_eq!(
            statuses(&output),
            ["sat", "unknown", "unknown", "unknown"],
            "{logic}: {output:?}"
        );
        let text = std::str::from_utf8(&output.stdout).unwrap();
        assert!(!text.contains("define-fun"), "{text}");
        assert_eq!(
            text.contains("no current sat model"),
            matches!(logic, "QF_DT" | "QF_UFDT"),
            "{text}"
        );
        assert!(text.contains("(:reason-unknown incomplete)"), "{text}");
    }
}
