#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;
use support::transcript;

const SIGNATURE: &str = "(declare-sort I 0)(declare-sort E 0)
    (declare-fun a () (Array I E))(declare-fun b () (Array I E))
    (declare-fun i () I)(declare-fun j () I)(declare-fun e () E)(declare-fun v () E)";

#[cfg(feature = "certify")]
#[test]
fn cli_qf_ax_core_readback_survives_refused_core_enablement() {
    let output = transcript(
        "(set-logic QF_AX)(get-option :produce-unsat-cores)
        (set-option :produce-unsat-cores true)(get-option :produce-unsat-cores)
        (assert false)(check-sat)(get-unsat-core)",
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let lines = text.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 5, "{text}");
    assert_eq!(lines[0], "false", "{text}");
    // After the logic, the option is refused as for any logic, and so is the core.
    assert!(lines[1].contains("start-mode option"), "{text}");
    assert_eq!(lines[2], "false", "{text}");
    assert_eq!(lines[3], "unsat", "{text}");
    assert!(lines[4].contains(":produce-unsat-cores is false"), "{text}");
}

/// The option set before the logic survives the logic's reset, so the array check serves a core.
#[cfg(feature = "certify")]
#[test]
fn cli_qf_ax_core_enabled_before_the_logic_answers_a_checked_core() {
    let output = transcript(
        &format!(
            "(set-option :produce-unsat-cores true)(set-logic QF_AX){SIGNATURE}
            (assert (! (= a b) :named same))(assert (! (distinct (select (store a i e) i) e) :named row))
            (check-sat)(get-option :produce-unsat-cores)(get-unsat-core)"
        ),
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\ntrue\n(row)\n", "{output:?}");
}

fn answer(body: &str, expected: &str) {
    let script = format!("(set-logic QF_AX){SIGNATURE}{body}(check-sat)");
    for args in [&[][..], &["--competition", "--stats"][..]] {
        let output = transcript(&script, args);
        assert!(output.status.success(), "{body}: {output:?}");
        assert!(output.stderr.is_empty(), "{body}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{body}: {output:?}");
    }
}

#[test]
fn cli_qf_ax_checks_read_over_write_and_extensionality() {
    for (body, expected) in [
        ("(assert (distinct (select (store a i e) i) e))", "unsat\n"),
        ("(assert (distinct i j))(assert (distinct (select (store a i e) j) (select a j)))", "unsat\n"),
        ("(assert (distinct (store a i (select a i)) a))", "unsat\n"),
        ("(assert (distinct i j))(assert (distinct (store (store a i e) j v) (store (store a j v) i e)))", "unsat\n"),
        ("(assert (distinct a b))", "sat\n"),
        ("(assert (distinct e v))(assert (= (select a i) e))(assert (= (select b i) v))", "sat\n"),
    ] {
        answer(body, expected);
    }
}

#[test]
fn cli_qf_ax_lowers_parallel_let_and_array_ite() {
    answer(
        "(assert (distinct (let ((x (store a i e)) (e v)) (select x i)) e))",
        "unsat\n",
    );
    answer(
        "(declare-fun p () Bool)(assert p)(assert (distinct (select (ite p (store a i e) b) i) e))",
        "unsat\n",
    );
}

#[test]
fn cli_qf_ax_definitions_use_array_sort_aliases() {
    let output = transcript(
        "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)
        (define-sort A () (Array I E))
        (define-fun upd ((x A) (k I) (v E)) A (store x k v))
        (define-fun rd ((x A) (k I)) E (select x k))
        (declare-fun a () A)(declare-fun i () I)(declare-fun e () E)
        (assert (distinct (rd (upd a i e) i) e))(check-sat)",
        &["--competition"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n", "{output:?}");
}

#[test]
fn cli_qf_ax_scopes_and_resets_keep_the_selected_logic() {
    let output = transcript(
        &format!(
            "(set-logic QF_AX){SIGNATURE}
        (assert (= a b))(push 1)(assert (distinct a b))(check-sat)(pop 1)(check-sat)
        (reset-assertions){SIGNATURE}(assert (distinct (store a i (select a i)) a))(check-sat)
        (reset)(set-logic QF_AX){SIGNATURE}(check-sat)"
        ),
        &["--competition"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\nsat\nunsat\nsat\n", "{output:?}");
}

#[test]
fn cli_qf_ax_named_core_errors_preserve_plain_protocol() {
    let script = format!("(set-logic QF_AX){SIGNATURE}(assert false)(check-sat)(get-unsat-core)");
    let output = transcript(&script, &[]);
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    // Certify builds serve array cores, refusing one only while the option is off.
    let core_refusal = if cfg!(feature = "certify") {
        ":produce-unsat-cores is false"
    } else {
        "UnsupportedArrayLogic"
    };
    assert!(text.contains(core_refusal), "{text}");
    let output = transcript(
        "(set-logic QF_AX)(set-option :produce-unsat-cores true)(assert false)(check-sat)",
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let refusal = if cfg!(feature = "certify") {
        "start-mode option"
    } else {
        "UnsupportedArrayUnsatCores"
    };
    assert!(text.contains(refusal), "{text}");
    assert!(text.ends_with("unsat\n"), "{text}");
}

#[test]
fn cli_qf_ax_single_query_and_parallel_profiles_are_silent() {
    for track in ["single-query", "parallel"] {
        let flag = format!("--competition={track}");
        let output = transcript(
            &format!(
                "(set-option :print-success false)(set-logic QF_AX){SIGNATURE}
                (assert (distinct (select (store a i e) i) e))(check-sat)"
            ),
            &[&flag, "--stats"],
        );
        assert!(output.status.success(), "{track}: {output:?}");
        assert!(output.stderr.is_empty(), "{track}: {output:?}");
        assert_eq!(output.stdout, b"unsat\n", "{track}: {output:?}");
    }
}

#[test]
fn cli_qf_ax_retained_command_lowering_checks_the_same_array_problem() {
    use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
    use axiom_smt::query::{CheckLimits, Logic, SessionConfig};
    use axiom_smt::reader::{ReadOutcome, SExprReader};
    use axiom_smt::session::{CheckStatus, Session};

    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfAx,
        ..SessionConfig::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("retained-array.smt2");
    reader
        .feed(
            format!("{SIGNATURE}(assert (distinct (select (store a i e) i) e))(check-sat)")
                .as_bytes(),
        )
        .unwrap();
    reader.finish();
    let mut checks = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            assert_eq!(session.check_prepared(prepared), Ok(CheckStatus::Unsat));
            checks += 1;
        }
    }
    assert_eq!(checks, 1);
}

#[test]
fn cli_qf_ax_capture_stays_incomplete_without_registered_array_roles() {
    let output = transcript(
        &format!(
            "(set-logic QF_AX){SIGNATURE}
            (assert (= (select (store a i e) i) e))(check-sat)"
        ),
        &["--capture-cli"],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("end\tincomplete\t0"), "{text}");
    assert!(
        !text
            .lines()
            .any(|line| matches!(line, "sat" | "unsat" | "unknown")),
        "{text}"
    );
}

#[test]
fn cli_qf_ax_refuses_unsupported_array_fragments_without_an_answer() {
    for signature in [
        "(declare-sort I 0)(declare-fun a () (Array I Bool))",
        "(declare-sort I 0)(declare-sort E 0)(declare-fun a () (Array I (Array I E)))",
        "(declare-sort I 0)(declare-sort E 0)(declare-fun f (I) E)",
    ] {
        let output = transcript(
            &format!("(set-logic QF_AX){signature}(check-sat)(get-info :reason-unknown)"),
            &["--competition"],
        );
        assert!(output.status.success(), "{signature}: {output:?}");
        assert!(output.stderr.is_empty(), "{signature}: {output:?}");
        assert_eq!(
            output.stdout, b"unknown\n(:reason-unknown array-reduction-incomplete)\n",
            "{signature}: {output:?}"
        );
    }
}

#[test]
fn cli_qf_ax_invalid_logic_change_preserves_the_current_array_problem() {
    let output = transcript(
        &format!(
            "(set-logic QF_AX){SIGNATURE}(assert (distinct (store a i (select a i)) a))
            (set-logic QF_UF)(check-sat)(reset)(assert true)(check-sat)"
        ),
        &[],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("set-logic is a start-mode command"), "{text}");
    assert!(text.ends_with("unsat\nsat\n"), "{text}");
}

#[cfg(feature = "proofs")]
#[test]
fn cli_qf_ax_rejects_the_unsupported_proof_mode() {
    let output = transcript("(set-logic QF_AX)", &["--proofs"]);
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("UnsupportedProofLogic(QfAx)"), "{text}");
}

#[cfg(feature = "proofs")]
#[test]
fn cli_qf_ax_rejected_proof_logic_cannot_produce_a_complete_capture() {
    let output = transcript(
        "(set-logic QF_AX)(assert true)(check-sat)",
        &["--capture-cli", "--proofs"],
    );
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("end\tincomplete\t1"), "{text}");
    assert!(
        !text
            .lines()
            .any(|line| matches!(line, "sat" | "unsat" | "unknown")),
        "{text}"
    );
}

#[test]
fn cli_qf_ax_rejected_array_signatures_preserve_the_current_answer() {
    for rejected in [
        "(declare-fun p () (Array I E))",
        "(declare-const p (Array I E))",
        "(declare-const named (Array I E))",
        "(declare-fun f ((Array I E) Missing) E)",
        "(declare-fun f ((Array I E)) Missing)",
        "(declare-fun f ((Array I E) (_ BitVec 8)) E)",
        "(define-sort I () (Array I E))",
        "(define-sort A () (Array (Array I E) Missing))",
    ] {
        let output = transcript(
            &format!(
                "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)
                (declare-fun p () Bool)(assert (! p :named named))(check-sat)
                {rejected}(get-info :all-statistics)(check-sat)"
            ),
            &[],
        );
        assert!(!output.status.success(), "{rejected}: {output:?}");
        assert!(output.stderr.is_empty(), "{rejected}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        let lines = text.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 4, "{rejected}: {text}");
        assert_eq!(lines[0], "sat", "{rejected}: {text}");
        assert!(lines[1].starts_with("(error "), "{rejected}: {text}");
        assert!(lines[2].starts_with("(:time "), "{rejected}: {text}");
        assert_eq!(lines[3], "sat", "{rejected}: {text}");
    }
}
