use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::time::Duration;

use axiom_smt::check_control::StopReason;
use axiom_smt::command::{execute, CommandOutcomeKind};
use axiom_smt::elaboration::elaborate;
use axiom_smt::query::{CancellationToken, CheckLimits, Logic, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{CheckStatus, Session, SessionError, UnknownReason};
use axiom_smt::term::Operator;

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("checked-bit-vector.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("complete input"),
        }
    }
}

fn session(script: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    for form in forms(script) {
        assert!(matches!(
            execute(&mut session, form, CheckLimits::default())
                .unwrap()
                .kind,
            CommandOutcomeKind::Applied(_)
        ));
    }
    session
}

fn cli(script: &str, arguments: &[&str]) -> Output {
    let mut child = Command::new("timeout")
        .args(["-s", "9", "30", env!("CARGO_BIN_EXE_axiom-smt")])
        .args(arguments)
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

fn paired(script: &str, expected: CheckStatus) {
    let mut session = session(script);
    let assertions: Vec<_> = session
        .assertions()
        .map(|assertion| assertion.term)
        .collect();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        expected
    );
    if expected == CheckStatus::Sat {
        let model = session.current_model_handle().unwrap();
        for root in assertions {
            assert_eq!(
                session.get_value(model, root).unwrap().as_bool(),
                Some(true)
            );
        }
    } else {
        assert!(session.current_model_handle().is_none());
    }
    let output = cli(&format!("(set-logic QF_BV){script}(check-sat)"), &[]);
    assert!(output.status.success(), "{output:?}");
    let expected = match expected {
        CheckStatus::Sat => "sat\n",
        CheckStatus::Unsat => "unsat\n",
        CheckStatus::Unknown(_) => "unknown\n",
    };
    assert_eq!(output.stdout, expected.as_bytes());
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn checked_one_bit_sat_agrees_through_cli_and_session() {
    paired(
        "(declare-const x (_ BitVec 1))(assert (= (bvnot x) #b0))",
        CheckStatus::Sat,
    );
}

#[test]
fn checked_one_bit_unsat_agrees_through_cli_and_session() {
    paired(
        "(declare-const x (_ BitVec 1))(assert (= x #b0))(assert (= x #b1))",
        CheckStatus::Unsat,
    );
}

#[test]
fn checked_multi_bit_overflow_comparison_sat_agrees_through_cli_and_session() {
    paired(
        "(declare-const x (_ BitVec 4))(assert (= x #xf))
        (assert (bvuaddo x #x1))(assert (bvult (bvadd x #x1) x))
        (assert (bvslt x #x0))(assert (= ((_ zero_extend 4) (bvadd x #x1)) #x00))",
        CheckStatus::Sat,
    );
}

#[test]
fn checked_multi_bit_overflow_comparison_unsat_agrees_through_cli_and_session() {
    paired(
        "(declare-const x (_ BitVec 4))(assert (= x #xf))
        (assert (bvuaddo x #x1))(assert (bvuge (bvadd x #x1) x))",
        CheckStatus::Unsat,
    );
}

#[test]
fn commuted_products_are_one_product_through_cli_and_session() {
    let declarations = "(declare-const a (_ BitVec 32))(declare-const b (_ BitVec 32))
        (declare-const c (_ BitVec 32))";
    paired(
        &format!(
            "{declarations}(assert (bvsle #x00000000 (bvadd c (bvmul a b))))
            (assert (not (bvsle #x00000000 (bvadd (bvmul b a) c))))"
        ),
        CheckStatus::Unsat,
    );
    paired(
        &format!(
            "{declarations}(assert (bvslt (bvadd c (bvmul a b)) #x00000000))
            (assert (= c (bvmul b a)))(assert (distinct (bvsub a b) (bvsub b a)))"
        ),
        CheckStatus::Sat,
    );
    // Distinct products keep their written operand order, so a left operand that folds to `b`
    // leaves two products of one circuit shape.
    paired(
        &format!(
            "{declarations}(assert (not (= (bvmul b a)
            (bvmul (bvadd b (bvmul b #x00000000)) a))))"
        ),
        CheckStatus::Unsat,
    );
}

#[test]
fn checked_three_distinct_bv1_values_are_unsat_through_cli_and_session() {
    paired(
        "(declare-const x (_ BitVec 1))(declare-const y (_ BitVec 1))
        (declare-const z (_ BitVec 1))(assert (distinct x y z))",
        CheckStatus::Unsat,
    );
}

#[test]
fn oversized_width_is_reasoned_incomplete_through_cli_and_session() {
    let script = "(declare-const x (_ BitVec 4294967295))
        (assert (= x (_ bv0 4294967295)))";
    paired(
        script,
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
    );
    let output = cli(
        &format!("(set-logic QF_BV){script}(check-sat)(get-info :reason-unknown)"),
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unknown\n(:reason-unknown incomplete)\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn unused_oversized_width_is_sat_through_cli_and_session() {
    paired(
        "(declare-const unused (_ BitVec 4294967295))",
        CheckStatus::Sat,
    );
}

#[test]
fn unsupported_four_operand_distinct_is_incomplete_through_cli_and_session() {
    paired(
        "(declare-const a (_ BitVec 2))(declare-const b (_ BitVec 2))
        (declare-const c (_ BitVec 2))(declare-const d (_ BitVec 2))
        (assert (distinct a b c d))",
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
    );
}

#[test]
fn construction_deadline_is_reasoned_unknown_through_cli_and_session() {
    let script = "(declare-const x (_ BitVec 4096))(declare-const y (_ BitVec 4096))
        (assert (bvult (bvmul x y) x))";
    let timeout = Duration::from_millis(1);
    let mut session = session(script);
    assert_eq!(
        session
            .check(
                &[],
                CheckLimits {
                    timeout: Some(timeout),
                    ..CheckLimits::default()
                }
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut)),
    );
    assert!(session.current_model_handle().is_none());
    let output = cli(
        &format!(
            "(set-logic QF_BV)(set-option :timeout {}){script}(check-sat)(get-info :reason-unknown)",
            timeout.as_millis()
        ),
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unknown\n(:reason-unknown timeout)\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn temporary_contradictory_assumptions_are_unsat_then_valid_check_recovers() {
    let script = "(declare-const p Bool)(declare-const x (_ BitVec 1))(assert (= x #b1))";
    let mut session = session(script);
    let p = session
        .apply(session.lookup_declaration("p").unwrap(), &[])
        .unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    assert_eq!(
        session
            .check(&[p, not_p, p], CheckLimits::default())
            .unwrap(),
        CheckStatus::Unsat
    );
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[not_p], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(handle, not_p).unwrap().as_bool(),
        Some(true)
    );
    assert_eq!(session.get_value(handle, p).unwrap().as_bool(), Some(false));
    let output = cli(
        &format!(
            "(set-logic QF_BV){script}(check-sat-assuming (p (not p) p))
        (check-sat-assuming ((not p)))(check-sat)"
        ),
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\nsat\nsat\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn checked_original_model_values_survive_definitions_and_extend_to_new_terms() {
    let script = "(declare-const x (_ BitVec 4))
        (define-fun successor ((v (_ BitVec 4))) (_ BitVec 4) (bvadd v #x1))
        (assert (= x #xf))(assert (= (successor x) #x0))";
    let mut session = session(script);
    let x = session
        .apply(session.lookup_declaration("x").unwrap(), &[])
        .unwrap();
    let sum = elaborate(&mut session, forms("(successor x)").remove(0))
        .unwrap()
        .term;
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    let value = session.get_value(handle, x).unwrap();
    assert_eq!(session.serialize_value(handle, value).unwrap(), "#b1111");
    let value = session.get_value(handle, sum).unwrap();
    assert_eq!(session.serialize_value(handle, value).unwrap(), "#b0000");
    let unseen = elaborate(&mut session, forms("(bvxor x #xa)").remove(0))
        .unwrap()
        .term;
    let value = session.get_value(handle, unseen).unwrap();
    assert_eq!(session.serialize_value(handle, value).unwrap(), "#b0101");
    let model = session.serialize_model(handle).unwrap();
    assert!(
        model.contains("(define-fun |x| () (_ BitVec 4) #b1111)"),
        "{model}"
    );
    let output = cli(
        &format!(
            "(set-option :produce-models true)(set-logic QF_BV){script}
        (check-sat)(get-model)(get-value (x (successor x) (bvxor x #xa)))"
        ),
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("sat\n"), "{stdout}");
    assert!(
        stdout.contains("(define-fun |x| () (_ BitVec 4) #b1111)"),
        "{stdout}"
    );
    assert!(stdout.contains("(x #b1111)"), "{stdout}");
    assert!(stdout.contains("((successor x) #b0000)"), "{stdout}");
    assert!(stdout.contains("((bvxor x #xa) #b0101)"), "{stdout}");
    assert!(output.stderr.is_empty());
}

#[test]
fn stopped_bv_check_recovers_through_session() {
    let mut session = session("(assert (= (bvadd #x1 #x2) #x3))");
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    assert!(matches!(
        session
            .check(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                }
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(_))
    ));
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn bv_proof_mode_rejects_the_logic_explicitly_through_session() {
    assert!(matches!(
        Session::try_with_config(SessionConfig {
            logic: Logic::QfBv,
            proof_mode: ProofMode::Enabled
        }),
        Err(SessionError::UnsupportedProofLogic(Logic::QfBv))
    ));
}

#[cfg(feature = "proofs")]
#[test]
fn bv_proof_mode_rejects_the_logic_explicitly_through_cli() {
    let output = cli("(set-logic QF_BV)(exit)", &["--proofs"]);
    assert!(!output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.lines().count(), 1, "{stdout}");
    assert!(stdout.starts_with("(error "), "{stdout}");
    assert!(stdout.contains("UnsupportedProofLogic(QfBv)"), "{stdout}");
    assert!(!stdout
        .lines()
        .any(|line| matches!(line, "sat" | "unsat" | "unknown")));
    assert!(output.stderr.is_empty());

    let recovery = cli(
        "(set-logic QF_BV)(declare-sort U 0)(declare-const x U)(assert false)(check-sat)(exit)",
        &["--proofs"],
    );
    assert!(!recovery.status.success(), "{recovery:?}");
    let stdout = String::from_utf8(recovery.stdout).unwrap();
    let lines: Vec<_> = stdout.lines().collect();
    assert_eq!(lines.len(), 2, "{stdout}");
    assert!(lines[0].starts_with("(error "), "{stdout}");
    assert!(lines[0].contains("UnsupportedProofLogic(QfBv)"), "{stdout}");
    assert_eq!(lines[1], "unsat", "{stdout}");
    assert!(recovery.stderr.is_empty());

    let competition = cli(
        "(set-logic QF_BV)(check-sat)",
        &["--proofs", "--competition"],
    );
    assert!(!competition.status.success(), "{competition:?}");
    assert_eq!(competition.stdout, b"(error \"command failed\")\n");
    assert!(competition.stderr.is_empty());
}
