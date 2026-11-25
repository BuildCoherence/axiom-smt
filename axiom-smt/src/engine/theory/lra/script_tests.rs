#![cfg(test)]

use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::ReadErrorKind;

fn plan(text: &str) -> ScriptPlan {
    check_script(
        text.as_bytes(),
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
    .unwrap()
}
fn failed(text: &str) -> ScriptFailure {
    check_script(
        text.as_bytes(),
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
    .unwrap_err()
}
fn reason(text: &str) -> ScriptRefusal {
    match failed(text) {
        ScriptFailure::Refused { reason, .. } => reason,
        other => panic!("expected command refusal, got {other:?}"),
    }
}
fn spelling<'a>(plan: &'a ScriptPlan, form: &SExpr) -> &'a str {
    std::str::from_utf8(&plan.source[form.span.start..form.span.end]).unwrap()
}

#[test]
fn script_lra_snapshot_retains_assertions_before_the_only_check() {
    let input = "(set-logic QF_LRA)(declare-const x Real)(assert (< x 2))(check-sat)(exit)";
    let actual = plan(input);
    assert_eq!(actual.logic, ScriptLogic::Lra);
    assert_eq!(actual.assertions.len(), 1);
    assert_eq!(spelling(&actual, &actual.assertions[0]), "(< x 2)");
    assert_eq!(
        &actual.source[actual.check_span.start..actual.check_span.end],
        b"(check-sat)"
    );
    assert_eq!(
        actual.commands.iter().map(|c| c.kind).collect::<Vec<_>>(),
        vec![
            SourceCommandKind::Logic,
            SourceCommandKind::Declaration(0),
            SourceCommandKind::Assertion(0),
            SourceCommandKind::CheckSat,
            SourceCommandKind::Exit,
        ]
    );
}
#[test]
fn script_rdl_uses_the_declared_logic() {
    let actual = plan("(set-logic QF_RDL)(declare-const x Real)(assert (< (- x 0) 1))(check-sat)");
    assert_eq!(actual.logic, ScriptLogic::Rdl);
}
#[test]
fn script_pure_arithmetic_uflra_needs_no_uninterpreted_declaration() {
    let actual = plan("(set-logic QF_UFLRA)(declare-const x Real)(assert (= x 0))(check-sat)");
    assert_eq!(actual.logic, ScriptLogic::UfLra);
}
#[test]
fn script_original_assertion_occurrences_preserve_spelling_and_order() {
    let actual =
        plan("(set-logic QF_LRA)(assert (= 0.10 (/ 1 10)))(assert (= 0.10 (/ 1 10)))(check-sat)");
    assert_eq!(actual.assertions.len(), 2);
    assert_ne!(actual.assertions[0].span, actual.assertions[1].span);
    for original in &actual.assertions {
        assert_eq!(spelling(&actual, original), "(= 0.10 (/ 1 10))");
    }
    assert!(actual.assertions[0].span.end < actual.assertions[1].span.start);
}
#[test]
fn script_unused_boolean_and_real_declarations_are_retained() {
    let actual =
        plan("(set-logic QF_LRA)(declare-const unused Real)(declare-const b Bool)(check-sat)");
    assert_eq!(
        actual.declarations,
        vec![
            ScriptDeclaration {
                name: "unused".into(),
                sort: ScriptSort::Real
            },
            ScriptDeclaration {
                name: "b".into(),
                sort: ScriptSort::Boolean
            },
        ]
    );
}
#[test]
fn script_zero_arity_declare_fun_is_a_constant() {
    let actual =
        plan("(set-logic QF_LRA)(declare-fun x () Real)(declare-fun b () Bool)(check-sat)");
    assert_eq!(actual.declarations[0].sort, ScriptSort::Real);
    assert_eq!(actual.declarations[1].sort, ScriptSort::Boolean);
}
#[test]
fn script_quoted_symbol_names_keep_the_reader_identity() {
    let actual =
        plan("(set-logic QF_LRA)(declare-const |x y| Real)(assert (= |x y| 1))(check-sat)");
    assert_eq!(actual.declarations[0].name, "x y");
    assert_eq!(spelling(&actual, &actual.assertions[0]), "(= |x y| 1)");
}
#[test]
fn script_definitions_and_assertions_keep_source_order() {
    let actual = plan("(set-logic QF_LRA)(declare-const x Real)(define-fun f ((p Real)) Real (+ p x))(assert (= (f 1) 2))(define-fun g () Bool (= x 1))(assert g)(check-sat)");
    assert_eq!(
        actual.commands.iter().map(|c| c.kind).collect::<Vec<_>>(),
        vec![
            SourceCommandKind::Logic,
            SourceCommandKind::Declaration(0),
            SourceCommandKind::Definition(0),
            SourceCommandKind::Assertion(0),
            SourceCommandKind::Definition(1),
            SourceCommandKind::Assertion(1),
            SourceCommandKind::CheckSat,
        ]
    );
    assert_eq!(actual.definitions[0].name, "f");
    assert_eq!(
        actual.definitions[0].parameters,
        vec![("p".into(), ScriptSort::Real)]
    );
    assert_eq!(actual.definitions[0].result, ScriptSort::Real);
    assert_eq!(spelling(&actual, &actual.definitions[0].body), "(+ p x)");
    assert_eq!(actual.definitions[1].result, ScriptSort::Boolean);
    assert_eq!(
        spelling(&actual, &actual.commands[2].form),
        "(define-fun f ((p Real)) Real (+ p x))"
    );
}
#[test]
fn script_let_and_parameter_shadowing_remain_original_source() {
    let actual = plan("(set-logic QF_LRA)(declare-const x Real)(define-fun f ((x Real)) Real (let ((x 1) (y x)) (+ x y)))(assert (= (f 2) 3))(check-sat)");
    assert_eq!(
        spelling(&actual, &actual.definitions[0].body),
        "(let ((x 1) (y x)) (+ x y))"
    );
    assert_eq!(actual.definitions[0].parameters[0].0, "x");
}
#[test]
fn script_allowed_metadata_keeps_the_declared_status() {
    let actual = plan(
        r#"(set-info :smt-lib-version 2.6)(set-info :source "a")(set-info :category "crafted")(set-info :license "BSD")(set-info :notes "n")(set-info :status unsat)(set-logic QF_LRA)(assert false)(check-sat)"#,
    );
    assert_eq!(actual.declared_status, Some(ScriptStatus::Unsat));
    assert_eq!(
        actual
            .commands
            .iter()
            .filter(|c| c.kind == SourceCommandKind::Metadata)
            .count(),
        6
    );
    assert_eq!(
        plan("(set-info :status sat)(set-logic QF_LRA)(check-sat)").declared_status,
        Some(ScriptStatus::Sat)
    );
    assert_eq!(
        plan("(set-logic QF_LRA)(check-sat)(set-info :status unknown)").declared_status,
        Some(ScriptStatus::Unknown)
    );
}
#[test]
fn script_boolean_observational_options_are_preserved() {
    let actual = plan("(set-option :print-success false)(set-option :produce-models true)(set-option :produce-proofs false)(set-option :produce-unsat-cores false)(set-option :produce-assignments true)(set-option :produce-unsat-assumptions false)(set-logic QF_LRA)(check-sat)");
    assert_eq!(
        actual
            .commands
            .iter()
            .filter(|c| c.kind == SourceCommandKind::Option)
            .count(),
        6
    );
}
#[test]
fn script_post_check_observations_are_preserved_without_executing_them() {
    let actual = plan(
        r#"(set-logic QF_LRA)(declare-const x Real)(check-sat)(get-model)(get-assertions)(get-proof)(get-unsat-core)(get-assignment)(get-unsat-assumptions)(get-value (x (+ x 1)))(get-info :status)(get-option :produce-models)(echo "done")(exit)"#,
    );
    assert_eq!(
        actual
            .commands
            .iter()
            .filter(|c| c.kind == SourceCommandKind::Observation)
            .count(),
        10
    );
    assert!(actual.assertions.is_empty());
}
#[test]
fn script_comments_and_doubled_quotes_are_parsed_by_the_existing_reader() {
    let actual = plan("; comment\n(set-info :source \"a \"\"quoted\"\" source\")\n(set-logic QF_LRA); tail\n(check-sat)");
    assert_eq!(actual.commands.len(), 3);
    assert_eq!(
        spelling(&actual, &actual.commands[0].form),
        "(set-info :source \"a \"\"quoted\"\" source\")"
    );
}
#[test]
fn script_missing_logic_is_named_before_semantic_work() {
    for input in [
        "(declare-const x Real)(check-sat)",
        "(assert true)(check-sat)",
        "(define-fun f () Bool true)(check-sat)",
        "(check-sat)",
        "",
    ] {
        assert_eq!(reason(input), ScriptRefusal::MissingLogic, "{input}");
    }
}
#[test]
fn script_unsupported_logic_is_not_replaced_by_lra() {
    assert_eq!(
        reason("(set-logic QF_UF)(check-sat)"),
        ScriptRefusal::UnsupportedLogic("QF_UF".into())
    );
    assert_eq!(
        reason("(set-logic |QF_LRA|)(check-sat)"),
        ScriptRefusal::UnsupportedLogic("QF_LRA".into())
    );
}
#[test]
fn script_multiple_logic_commands_are_named() {
    assert_eq!(
        reason("(set-logic QF_LRA)(set-logic QF_RDL)(check-sat)"),
        ScriptRefusal::MultipleLogic
    );
}
#[test]
fn script_logic_cannot_be_added_after_a_check() {
    assert_eq!(
        reason("(set-logic QF_LRA)(check-sat)(set-logic QF_LRA)"),
        ScriptRefusal::MultipleLogic
    );
}
#[test]
fn script_missing_check_is_named_at_end_of_input() {
    assert_eq!(
        reason("(set-logic QF_LRA)(assert true)"),
        ScriptRefusal::MissingCheckSat
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(exit)"),
        ScriptRefusal::MissingCheckSat
    );
}
#[test]
fn script_multiple_checks_are_named() {
    assert_eq!(
        reason("(set-logic QF_LRA)(check-sat)(check-sat)"),
        ScriptRefusal::MultipleCheckSat
    );
}
#[test]
fn script_state_changing_tails_cannot_change_the_snapshot() {
    for (tail, command) in [
        ("(assert false)", "assert"),
        ("(declare-const x Real)", "declare-const"),
        ("(declare-fun b () Bool)", "declare-fun"),
        ("(define-fun f () Real 0)", "define-fun"),
        ("(set-option :produce-models true)", "set-option"),
        ("(declare-sort U 0)", "declare-sort"),
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)(check-sat){tail}")),
            ScriptRefusal::StateChangingTail(command.into()),
            "{tail}"
        );
    }
}
#[test]
fn script_push_and_pop_are_named_incremental_refusals() {
    for command in ["push", "pop"] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)({command} 1)(check-sat)")),
            ScriptRefusal::IncrementalCommand(command.into())
        );
    }
}
#[test]
fn script_reset_commands_are_named_refusals() {
    for command in ["reset", "reset-assertions"] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)({command})(check-sat)")),
            ScriptRefusal::ResetCommand(command.into())
        );
    }
}
#[test]
fn script_assumption_checks_are_named_refusals() {
    assert_eq!(
        reason("(set-logic QF_LRA)(check-sat-assuming ())"),
        ScriptRefusal::AssumptionsUnsupported
    );
}
#[test]
fn script_unknown_and_recursive_commands_are_named_refusals() {
    assert_eq!(
        reason("(set-logic QF_LRA)(invent-result)(check-sat)"),
        ScriptRefusal::UnsupportedCommand("invent-result".into())
    );
    for command in ["define-fun-rec", "define-funs-rec"] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)({command})(check-sat)")),
            ScriptRefusal::RecursionUnsupported(command.into())
        );
    }
}
#[test]
fn script_malformed_command_heads_are_refused() {
    for input in [
        "true",
        "()",
        "((assert) true)",
        "(|assert| true)",
        "(1 true)",
    ] {
        assert_eq!(reason(input), ScriptRefusal::InvalidCommand, "{input}");
    }
}
#[test]
fn script_allowlisted_commands_validate_exact_arity() {
    for (form, command, expected, actual) in [
        ("(set-logic)", "set-logic", 1, 0),
        ("(set-info :status)", "set-info", 2, 1),
        ("(set-option :produce-models)", "set-option", 2, 1),
        ("(declare-const x)", "declare-const", 2, 1),
        ("(declare-fun x ())", "declare-fun", 3, 2),
        ("(define-fun f () Real)", "define-fun", 4, 3),
        ("(assert true false)", "assert", 1, 2),
        ("(check-sat true)", "check-sat", 0, 1),
        ("(declare-sort U)", "declare-sort", 2, 1),
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA){form}")),
            ScriptRefusal::Arity {
                command: command.into(),
                expected,
                actual
            },
            "{form}"
        );
    }
    for (form, command, expected, actual) in [
        ("(get-model x)", "get-model", 0, 1),
        ("(get-value)", "get-value", 1, 0),
        ("(get-info)", "get-info", 1, 0),
        ("(get-option)", "get-option", 1, 0),
        ("(echo)", "echo", 1, 0),
        ("(exit 1)", "exit", 0, 1),
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)(check-sat){form}")),
            ScriptRefusal::Arity {
                command: command.into(),
                expected,
                actual
            },
            "{form}"
        );
    }
}
#[test]
fn script_unsupported_and_nonboolean_options_are_named() {
    assert_eq!(
        reason("(set-option :random-seed 1)(set-logic QF_LRA)(check-sat)"),
        ScriptRefusal::UnsupportedOption(":random-seed".into())
    );
    assert_eq!(
        reason("(set-option :produce-models 1)(set-logic QF_LRA)(check-sat)"),
        ScriptRefusal::InvalidOptionValue(":produce-models".into())
    );
    assert_eq!(
        reason("(set-option :produce-models |true|)(set-logic QF_LRA)(check-sat)"),
        ScriptRefusal::InvalidOptionValue(":produce-models".into())
    );
}
#[test]
fn script_metadata_and_status_failures_are_named() {
    assert_eq!(
        reason("(set-info :status yes)(set-logic QF_LRA)(check-sat)"),
        ScriptRefusal::InvalidStatus
    );
    assert_eq!(
        reason("(set-info :status sat)(set-info :status sat)(set-logic QF_LRA)(check-sat)"),
        ScriptRefusal::DuplicateStatus
    );
}
#[test]
fn script_observations_need_the_check_and_well_formed_arguments() {
    for (form, command) in [
        ("(get-model)", "get-model"),
        ("(get-value (x))", "get-value"),
        ("(get-info :status)", "get-info"),
        ("(echo \"a\")", "echo"),
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA){form}(check-sat)")),
            ScriptRefusal::ObservationBeforeCheck(command.into())
        );
    }
    for (form, command) in [
        ("(get-value ())", "get-value"),
        ("(get-value x)", "get-value"),
        ("(get-info status)", "get-info"),
        ("(get-option produce-models)", "get-option"),
        ("(echo 1)", "echo"),
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)(check-sat){form}")),
            ScriptRefusal::MalformedArgument(command.into())
        );
    }
}
#[test]
fn script_every_command_after_exit_is_named() {
    for tail in [
        "(set-info :notes \"n\")",
        "(get-model)",
        "(check-sat)",
        "(exit)",
    ] {
        assert_eq!(
            reason(&format!("(set-logic QF_LRA)(check-sat)(exit){tail}")),
            ScriptRefusal::CommandAfterExit
        );
    }
}
#[test]
fn script_actual_uninterpreted_declarations_are_typed_incomplete() {
    for input in [
        "(set-logic QF_UFLRA)(declare-fun f (Real) Real)(check-sat)",
        "(set-logic QF_UFLRA)(declare-fun f (Bool) Bool)(check-sat)",
        "(set-logic QF_UFLRA)(declare-sort U 0)(check-sat)",
    ] {
        assert_eq!(
            failed(input),
            ScriptFailure::Incomplete(ScriptIncomplete::UnsupportedUfCombination),
            "{input}"
        );
    }
}
#[test]
fn script_unknown_and_compound_sorts_are_named() {
    assert_eq!(
        reason("(set-logic QF_LRA)(declare-const x Int)(check-sat)"),
        ScriptRefusal::UnsupportedSort("Int".into())
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(declare-const x (_ BitVec 3))(check-sat)"),
        ScriptRefusal::UnsupportedSort("compound sort".into())
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(declare-const x |Real|)(check-sat)"),
        ScriptRefusal::UnsupportedSort("Real".into())
    );
}
#[test]
fn script_duplicate_symbol_identity_is_refused_across_declarations_and_definitions() {
    for input in [
        "(set-logic QF_LRA)(declare-const x Real)(declare-const |x| Real)(check-sat)",
        "(set-logic QF_LRA)(declare-const x Real)(define-fun x () Real 0)(check-sat)",
        "(set-logic QF_LRA)(define-fun x () Real 0)(declare-fun x () Real)(check-sat)",
    ] {
        assert_eq!(reason(input), ScriptRefusal::DuplicateSymbol("x".into()));
    }
}
#[test]
fn script_definition_parameter_structure_is_validated() {
    assert_eq!(
        reason("(set-logic QF_LRA)(define-fun f ((x Real) (x Real)) Real x)(check-sat)"),
        ScriptRefusal::DuplicateParameter("x".into())
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(define-fun f x Real x)(check-sat)"),
        ScriptRefusal::MalformedArgument("define-fun".into())
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(define-fun f ((x)) Real x)(check-sat)"),
        ScriptRefusal::Arity {
            command: "define-fun".into(),
            expected: 2,
            actual: 1
        }
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(declare-const 1 Real)(check-sat)"),
        ScriptRefusal::MalformedArgument("declare-const".into())
    );
    assert_eq!(
        reason("(set-logic QF_LRA)(declare-fun x Real Real)(check-sat)"),
        ScriptRefusal::MalformedArgument("declare-fun".into())
    );
    assert_eq!(
        reason("(set-logic QF_UFLRA)(declare-sort U x)(check-sat)"),
        ScriptRefusal::MalformedArgument("declare-sort".into())
    );
}
#[test]
fn script_reader_errors_and_refusal_locations_are_retained() {
    assert!(matches!(
        failed("(set-logic QF_LRA)(check-sat)("),
        ScriptFailure::Reader(ReadError {
            kind: ReadErrorKind::UnterminatedList,
            ..
        })
    ));
    let bad_bytes = check_script(
        b"\xff",
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    );
    assert!(matches!(
        bad_bytes,
        Err(ScriptFailure::Reader(ReadError {
            kind: ReadErrorKind::InvalidEncoding,
            ..
        }))
    ));
    let input = "(set-logic QF_LRA)(assert)";
    let ScriptFailure::Refused {
        span: Some(span), ..
    } = failed(input)
    else {
        panic!("missing refusal source location");
    };
    assert_eq!(&input.as_bytes()[span.start..span.end], b"(assert)");
}
#[test]
fn script_node_budget_cancellation_and_timeout_never_return_a_partial_plan() {
    let input = b"(set-logic QF_LRA)(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    for limit in [0, 4] {
        assert_eq!(
            check_script(input, &control, limit),
            Err(ScriptFailure::Incomplete(
                ScriptIncomplete::CommandNodeBudget { limit }
            ))
        );
    }
    assert!(check_script(input, &control, 5).is_ok());
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancelled),
        timeout: None,
    });
    assert_eq!(
        check_script(input, &control, usize::MAX),
        Err(ScriptFailure::Stopped(StopReason::Cancelled))
    );
    let zero_time = CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        cancellation: None,
    });
    assert_eq!(
        check_script(input, &zero_time, usize::MAX),
        Err(ScriptFailure::Stopped(StopReason::TimedOut))
    );
    let polls = Rc::new(Cell::new(0));
    let counted = Rc::clone(&polls);
    let middle = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            counted.set(counted.get() + 1);
            if counted.get() >= 6 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert_eq!(
        check_script(input, &middle, usize::MAX),
        Err(ScriptFailure::Stopped(StopReason::TimedOut))
    );
    assert_eq!(polls.get(), 6);
}

#[test]
fn script_ignores_unused_metadata_attributes() {
    for metadata in [
        "(set-info :author \"fixture\")",
        "(set-info :difficulty 1)",
        "(set-info :foo (nested (value 1)))",
        "(set-info :foo)",
    ] {
        let actual = plan(&format!(
            "{metadata}(set-info :status unsat)(set-logic QF_LRA)(assert false)(check-sat)"
        ));
        assert_eq!(actual.declared_status, Some(ScriptStatus::Unsat));
        assert_eq!(
            actual
                .commands
                .iter()
                .filter(|c| c.kind == SourceCommandKind::Metadata)
                .count(),
            2
        );
    }
}
