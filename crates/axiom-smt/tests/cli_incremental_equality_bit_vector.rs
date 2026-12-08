use std::io::Write;
use std::process::{Command, Output, Stdio};

use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CheckLimits, Logic, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, QueryAssumption, Session, SessionError, UnknownReason};
use axiom_smt::term::BitVectorOperator;

fn cli(script: &str, competition: bool) -> Output {
    let mut command = Command::new("timeout");
    command.args(["-s", "KILL", "60", env!("CARGO_BIN_EXE_axiom-smt")]);
    if competition {
        command.arg("--competition");
    }
    let mut child = command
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

fn clean(script: &str, expected: &str) {
    for competition in [false, true] {
        let output = cli(script, competition);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    }
}

#[test]
fn declared_state_projections_refute_bit_vectors_and_restore_scopes() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})
                (declare-sort S 0)(declare-const s S)
                (declare-fun value (S) (_ BitVec 8))
                (assert (= (value s) #x01))
                (push 1)(assert (= (value s) #x02))(check-sat)
                (pop 1)(check-sat)(get-info :reason-unknown)
                (reset-assertions)(declare-const x (_ BitVec 1))
                (assert (= x #b1))(check-sat)(get-value (x))"
            ),
            "unsat\nunknown\n(:reason-unknown incomplete)\nsat\n((x #b1))\n",
        );
    }
}

#[test]
fn state_projection_refutations_keep_variadic_operators() {
    let prefix = "(set-logic QF_UFBV)(declare-sort S 0)(declare-const s S)
        (declare-fun value (S) (_ BitVec 1))";
    for body in [
        "(assert (and true false true))",
        "(assert (not (or true false true)))",
        "(assert (xor true false true))",
        "(assert (=> true true false))",
        "(assert (= (value s) (value s) #b0 #b0))(assert (= (value s) #b1))",
        "(assert (distinct (concat (value s) #b0 #b1) (concat (value s) #b01)))",
        "(assert (distinct (bvand (value s) #b1 #b1) (value s)))",
        "(assert (distinct (bvor (value s) #b0 #b0) (value s)))",
        "(assert (distinct (bvxor (value s) #b0 #b0) (value s)))",
        "(assert (distinct (bvadd (value s) #b0 #b0) (value s)))",
        "(assert (distinct (bvmul (value s) #b1 #b1) (value s)))",
    ] {
        clean(&format!("{prefix}{body}(check-sat)"), "unsat\n");
    }
}

#[test]
fn array_valued_state_projections_keep_read_over_write_and_equality() {
    let prefix = "(set-logic QF_AUFBV)(declare-sort S 0)(declare-const s S)
        (declare-fun memory (S) (Array (_ BitVec 2) (_ BitVec 3)))";
    for body in [
        "(assert (distinct (select (store (memory s) #b01 #b101) #b01) #b101))",
        "(assert (= (memory s) (store (memory s) #b01 #b101)))
         (assert (distinct (select (memory s) #b01) #b101))",
        "(assert (not (= (store (memory s) #b01 #b101)
                        (store (memory s) #b01 #b101))))",
        "(assert (not (= (store (memory s) #b01 (select (memory s) #b01)) (memory s))))",
    ] {
        clean(&format!("{prefix}{body}(check-sat)"), "unsat\n");
    }
}

#[test]
fn array_valued_state_projections_keep_definitions_aliases_and_scopes() {
    clean(
        "(set-logic QF_AUFBV)(declare-sort S 0)(declare-const s S)
         (define-sort A () (Array (_ BitVec 2) (_ BitVec 3)))
         (declare-fun |#b| (S) A)
         (define-fun update ((a A) (v (_ BitVec 3))) A (store a #b01 v))
         (push 1)
         (assert (distinct (select (ite true (update (|#b| s) #b101) (|#b| s)) #b01) #b101))
         (check-sat)(pop 1)(check-sat)(get-info :reason-unknown)",
        "unsat\nunknown\n(:reason-unknown incomplete)\n",
    );
}

#[test]
fn array_valued_state_satisfiability_keeps_native_model_validation() {
    clean(
        "(set-logic QF_AUFBV)(declare-sort S 0)(declare-const s S)
         (declare-fun memory (S) (Array (_ BitVec 2) (_ BitVec 3)))
         (assert (= (select (memory s) #b01) #b101))(check-sat)(get-info :reason-unknown)",
        "unknown\n(:reason-unknown incomplete)\n",
    );
    clean(
        "(set-option :produce-models true)(set-logic QF_AUFBV)
         (declare-const a (Array (_ BitVec 1) (_ BitVec 2)))
         (assert (= (select a #b0) #b10))(assert (= (select a #b1) #b01))
         (check-sat)(get-value ((select a #b0) (select a #b1) (select (store a #b0 #b11) #b1)))",
        "sat\n(((select a #b0) #b10) ((select a #b1) #b01) ((select (store a #b0 #b11) #b1) #b01))\n",
    );
}

#[test]
fn native_state_array_refutations_leave_other_array_domains_incomplete() {
    for sort in [
        "(Array S (_ BitVec 1))",
        "(Array (_ BitVec 1) (Array (_ BitVec 1) (_ BitVec 1)))",
    ] {
        clean(&format!("(set-logic QF_AUFBV)(declare-sort S 0)(declare-const a {sort})(assert false)(check-sat)(get-info :reason-unknown)"), "unknown\n(:reason-unknown incomplete)\n");
    }
}

#[test]
fn declared_state_refutations_keep_literal_tokens_and_live_definitions() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-logic {logic})(declare-sort |#b| 0)
                (declare-const |#x1| |#b|)
                (define-fun |(_ bv0 1)| ((x |#b|)) (_ BitVec 2) #b01)
                (assert (distinct (|(_ bv0 1)| |#x1|) #b01))(check-sat)
                (reset)(set-logic {logic})(declare-sort U 0)(declare-const u U)
                (declare-fun f (U) (_ BitVec 2))
                (assert (= (f u) ((_ extract 1 0) #b1111)))
                (assert (not (= (f u) #b11)))(check-sat)"
            ),
            "unsat\nunsat\n",
        );
    }
}

#[test]
fn state_projection_assumptions_keep_the_native_answer_and_reason() {
    // The opaque producer `next` keeps the native finite-domain refutation out of the check.
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-logic {logic})(declare-sort S 0)(declare-const s S)
                (declare-fun next (S) S)(declare-fun value (S) (_ BitVec 1))
                (assert (= (value (next s)) #b0))(assert (= (value (next s)) #b1))
                (check-sat)(check-sat-assuming ())(get-info :reason-unknown)"
            ),
            "unsat\nunknown\n(:reason-unknown incomplete)\n",
        );
    }
}

#[test]
fn state_projection_unknowns_never_publish_an_unchecked_model() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        let output = cli(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})
                (declare-sort S 0)(declare-const s S)
                (declare-fun value (S) (_ BitVec 1))
                (assert (= (value s) #b1))(check-sat)(get-model)"
            ),
            true,
        );
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(output.stdout.starts_with(b"unknown\n(error "), "{output:?}");
    }
}

#[test]
fn state_projection_refutations_have_no_unknown_reason() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        let output = cli(
            &format!(
                "(set-logic {logic})(declare-sort S 0)(declare-const s S)
                (declare-fun value (S) (_ BitVec 1))
                (assert (= (value s) #b0))(assert (= (value s) #b1))
                (check-sat)(push 0)(pop 0)(set-option :timeout 100)
                (get-info :reason-unknown)"
            ),
            true,
        );
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(output.stdout.starts_with(b"unsat\n(error "), "{output:?}");
        assert!(
            !output.stdout.windows(10).any(|s| s == b"incomplete"),
            "{output:?}"
        );
    }
}

#[test]
fn rejected_state_projection_mutations_disable_the_source_shadow() {
    // The opaque producer `next` keeps the native finite-domain refutation out of the check.
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        let output = cli(
            &format!(
                "(set-logic {logic})(declare-sort S 0)(declare-const s S)
                (declare-fun next (S) S)(declare-fun value (S) (_ BitVec 1))
                (assert (= (value (next s)) #b0))(assert (= (value (next s)) #b1))
                (check-sat)(pop 1)(get-info :reason-unknown)
                (check-sat)(get-info :reason-unknown)"
            ),
            false,
        );
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("unsat\n(error "), "{text}");
        assert_eq!(
            text.lines()
                .filter(|line| line.starts_with("(error "))
                .count(),
            2,
            "{text}"
        );
        assert!(
            text.ends_with("unknown\n(:reason-unknown incomplete)\n"),
            "{text}"
        );
    }
}

#[test]
fn state_projection_prefixes_keep_native_sort_validation() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        for sort in ["Int", "Real"] {
            let output = cli(
                &format!(
                    "(set-logic {logic})(declare-sort S 0)
                    (declare-const x {sort})(check-sat)"
                ),
                true,
            );
            assert!(!output.status.success(), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, b"(error \"command failed\")\n");
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn state_projection_core_producers_keep_the_native_route() {
    // The opaque producer `next` keeps the native finite-domain refutation out of the check.
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-option :produce-unsat-cores true)(set-logic {logic})
                (declare-sort S 0)(declare-const s S)
                (declare-fun next (S) S)(declare-fun value (S) (_ BitVec 1))
                (assert (! (= (value (next s)) #b0) :named a))
                (assert (! (= (value (next s)) #b1) :named b))
                (check-sat)(get-info :reason-unknown)"
            ),
            "unknown\n(:reason-unknown incomplete)\n",
        );
    }
}

#[test]
fn mixed_logic_names_select_existing_bit_vector_sessions() {
    for (name, expected) in [
        ("QF_UFBVLIA", Logic::QfUfBv),
        ("QF_AUFBVLIA", Logic::QfAufbv),
        ("QF_AUFBVNIA", Logic::QfAufbv),
    ] {
        let mut session = Session::new();
        let mut reader = SExprReader::new("mixed-bit-vector.smt2");
        reader
            .feed(format!("(set-logic {name})").as_bytes())
            .unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("complete logic command");
        };
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        assert!(matches!(
            outcome.kind,
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) if logic == expected
        ));
    }
}

#[test]
fn mixed_logic_prefixes_check_functions_values_and_scopes() {
    for logic in ["QF_UFBVLIA", "QF_AUFBVLIA", "QF_AUFBVNIA"] {
        clean(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})
                (push 1)(assert false)(check-sat)(pop 1)
                (declare-fun x () (_ BitVec 2))
                (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
                (assert (= x #b01))(assert (= (f x) #b10))
                (check-sat)(get-value (x (f x)))
                (push 1)(assert (= (f #b01) #b11))(check-sat)(pop 1)
                (check-sat)"
            ),
            "unsat\nsat\n((x #b01) ((f x) #b10))\nunsat\nsat\n",
        );
    }
}

#[test]
fn mixed_array_logic_prefixes_check_arrays_and_scopes() {
    for logic in ["QF_AUFBVLIA", "QF_AUFBVNIA"] {
        clean(
            &format!(
                "(set-logic {logic})
                (declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))
                (declare-fun b () (Array (_ BitVec 2) (_ BitVec 2)))
                (assert (= b (store a #b00 #b10)))(check-sat)
                (push 1)(assert (distinct (select b #b00) #b10))(check-sat)
                (pop 1)(check-sat)"
            ),
            "sat\nunsat\nsat\n",
        );
    }
}

#[test]
fn native_bit_vector_logics_stop_before_integer_or_real_syntax() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        for command in [
            "(declare-fun i () Int)",
            "(declare-fun r () Real)",
            "(declare-fun string (Int) (_ BitVec 32))",
            "(assert (= (bv2nat #b1) 1))",
            "(assert (= (ubv_to_int #b1) 1))",
            "(assert (= ((_ int2bv 1) 1) #b1))",
            "(assert (= ((_ nat2bv 1) 1) #b1))",
        ] {
            let output = cli(
                &format!(
                    "(set-logic {logic})(push 1)(assert false)(check-sat)(pop 1)
                    {command}(check-sat)"
                ),
                true,
            );
            assert!(!output.status.success(), "{logic}: {command}: {output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, b"unsat\n(error \"command failed\")\n");
        }
    }
}

#[test]
fn array_equality_chains_check_every_adjacent_pair_and_restore_scopes() {
    for logic in ["QF_ABV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-logic {logic})
                (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
                (declare-const b (Array (_ BitVec 1) (_ BitVec 1)))
                (declare-const c (Array (_ BitVec 1) (_ BitVec 1)))
                (declare-const d (Array (_ BitVec 1) (_ BitVec 1)))
                (assert (= a b c d))(check-sat)
                (push 1)(assert (distinct (select b #b0) (select c #b0)))(check-sat)
                (pop 1)(check-sat)
                (push 1)(assert (distinct (select c #b1) (select d #b1)))(check-sat)
                (pop 1)(check-sat)"
            ),
            "sat\nunsat\nsat\nunsat\nsat\n",
        );
    }
}

#[test]
fn equality_chain_sort_and_arity_errors_preserve_the_query() {
    for assertion in ["(= a)", "(= a a #b0)"] {
        let output = cli(
            &format!(
                "(set-logic QF_ABV)
                (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
                (assert {assertion})(check-sat)"
            ),
            false,
        );
        assert!(!output.status.success(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            text.lines()
                .filter(|line| line.starts_with("(error "))
                .count(),
            1,
            "{text}"
        );
        assert!(text.ends_with("sat\n"), "{text}");
    }
}

#[test]
fn invalid_native_equality_chain_preserves_term_storage() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    })
    .unwrap();
    let first = session.bit_vector_literal("0", 1).unwrap();
    let second = session.bit_vector_literal("0", 2).unwrap();
    let before = session.stats();
    assert!(session
        .bit_vector_apply(BitVectorOperator::Equal, &[first, first, second])
        .is_err());
    assert_eq!(session.stats(), before);
}

#[test]
fn compound_boolean_assumptions_are_query_local_unknowns() {
    for logic in ["QF_BV", "QF_UFBV", "QF_ABV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-logic {logic})(declare-const p Bool)
                (check-sat-assuming ((= #b0 #b1)))(get-info :reason-unknown)
                (check-sat)
                (check-sat-assuming (true))(get-info :reason-unknown)
                (check-sat-assuming (p (not p) (= #b0 #b0)))(get-info :reason-unknown)
                (check-sat-assuming (p (not p)))
                (push 1)(assert false)
                (check-sat-assuming ((or p (not p))))(get-info :reason-unknown)
                (check-sat)(pop 1)(check-sat)"
            ),
            "unknown\n(:reason-unknown incomplete)\nsat\nunknown\n(:reason-unknown incomplete)\nunknown\n(:reason-unknown incomplete)\nunsat\nunknown\n(:reason-unknown incomplete)\nunsat\nsat\n",
        );
    }
}

#[test]
fn refused_assumptions_expose_no_weaker_snapshot() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("assumptions.smt2");
    reader.feed(b"(check-sat-assuming ((= #b0 #b1)))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            assert!(prepared.snapshot().is_none());
            assert_eq!(
                session.check_prepared(prepared).unwrap(),
                CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
            );
        }
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn uncontrolled_capture_rejects_unsupported_assumptions() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    })
    .unwrap();
    for text in ["false", "(= #b0 #b1)"] {
        let mut reader = SExprReader::new("assumptions.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected an assumption");
        };
        let source = axiom_smt::elaboration::elaborate(&mut session, form).unwrap();
        assert!(matches!(
            session
                .prepare_query_inputs(&[QueryAssumption::Textual(&source)], CheckLimits::default()),
            Err(SessionError::InvalidTextualAssumption)
        ));
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
}

#[test]
fn unsupported_assumptions_retire_the_previous_model() {
    let output = cli(
        "(set-option :produce-models true)(set-logic QF_BV)(declare-const p Bool)
        (check-sat)(get-value (p))
        (check-sat-assuming ((and p (not p))))(get-value (p))
        (check-sat)(get-value (p))",
        false,
    );
    assert!(!output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines.len(), 6, "{text}");
    assert_eq!(lines[0], "sat");
    assert!(lines[1].starts_with("((p "), "{text}");
    assert_eq!(lines[2], "unknown");
    assert_eq!(lines[3], "(error \"no current sat model\")");
    assert_eq!(lines[4], "sat");
    assert!(lines[5].starts_with("((p "), "{text}");
}

#[test]
fn non_boolean_assumptions_remain_errors_and_uf_literals_keep_their_contract() {
    for script in [
        "(set-logic QF_BV)(check-sat-assuming (#b0))(check-sat)",
        "(set-logic QF_BV)(check-sat-assuming ((= #b0 #b0) #b0))(check-sat)",
        "(set-logic QF_UF)(check-sat-assuming (true))(check-sat)",
    ] {
        let output = cli(script, false);
        assert!(!output.status.success(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("InvalidTextualAssumption"), "{text}");
        assert!(text.ends_with("sat\n"), "{text}");
        assert!(!text.lines().any(|line| line == "unknown"), "{text}");
        let stopped = cli(script, true);
        assert!(!stopped.status.success(), "{stopped:?}");
        assert_eq!(stopped.stdout, b"(error \"command failed\")\n");
    }
}

#[test]
fn declared_sort_terms_definitions_and_aliases_restore_scopes() {
    for logic in ["QF_UFBV", "QF_AUFBV"] {
        clean(
            &format!(
                "(set-logic {logic})(push 1)(declare-sort U 0)(define-sort A () U)
                (declare-const u A)(declare-fun f (U) (_ BitVec 1))
                (define-fun g ((x U)) U x)
                (assert (= u (g u)))(assert (= (f u) #b0))
                (check-sat)(get-info :reason-unknown)
                (push 1)(assert false)(check-sat)
                (pop 1)(pop 1)(check-sat)
                (push 1)(declare-sort U 0)(declare-const u U)
                (assert (= u u u))(check-sat)(get-info :reason-unknown)
                (pop 1)(assert false)(check-sat)"
            ),
            "unknown\n(:reason-unknown incomplete)\nunsat\nsat\nunknown\n(:reason-unknown incomplete)\nunsat\n",
        );
    }
}

#[test]
fn declared_sorts_keep_distinct_identities_and_reject_boolean_coercion() {
    for assertion in ["(= u true)", "(= u v)", "(bvnot u)"] {
        let output = cli(
            &format!(
                "(set-logic QF_UFBV)(declare-sort U 0)(declare-sort V 0)
                (declare-const u U)(declare-const v V)
                (assert {assertion})(check-sat)(get-info :reason-unknown)"
            ),
            false,
        );
        assert!(!output.status.success(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            text.lines()
                .filter(|line| line.starts_with("(error "))
                .count(),
            1,
            "{text}"
        );
        assert!(
            text.ends_with("unknown\n(:reason-unknown incomplete)\n"),
            "{text}"
        );
    }
}

#[test]
fn array_value_requests_name_the_refusal_and_preserve_scalar_model_access() {
    for value in ["a", "(store a #b0 #b1)", "(ite true a a)"] {
        let output = cli(
            &format!(
                "(set-option :produce-models true)(set-logic QF_ABV)
                (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
                (assert (= (select a #b0) #b1))(check-sat)
                (get-value ({value}))(get-value ((select a #b0)))(check-sat)"
            ),
            false,
        );
        assert!(!output.status.success(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        let lines: Vec<_> = text.lines().collect();
        assert_eq!(lines.len(), 4, "{text}");
        assert_eq!(lines[0], "sat");
        assert_eq!(
            lines[1],
            "(error \"model access error: Input(UnsupportedModelQuery)\")"
        );
        assert!(lines[2].starts_with("(((select a #b0) "), "{text}");
        assert_eq!(lines[3], "sat");
        assert!(!text.contains("Internal"), "{text}");
    }
}
