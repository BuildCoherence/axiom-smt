use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    child.wait_with_output().unwrap()
}

#[test]
fn quantified_bv_scopes_keep_checked_answers_and_restore_ground_answers() {
    let script = "(set-logic BV)
        (define-sort Word () (_ BitVec 4))
        (declare-const x Word)
        (declare-const p Bool)
        (define-fun next ((v Word)) Word (bvadd v #b0001))
        (assert (= (next x) #b0010))(check-sat)
        (push 1)(assert (forall ((y Word)) (= (bvadd y x) y)))
        (check-sat)(check-sat-assuming (p (not p)))
        (push 1)(assert false)(check-sat)(pop 1)(check-sat)
        (pop 1)(check-sat)
        (push 1)(assert false)(check-sat)
        (push 1)(assert (exists ((y Word)) (= y x)))(check-sat)
        (pop 1)(check-sat)(pop 1)(check-sat)";
    for args in [&[][..], &["--competition"][..]] {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(
            output.stdout,
            b"sat\nunsat\nunsat\nunsat\nunsat\nsat\nunsat\nunsat\nunsat\nsat\n"
        );
    }
}

#[test]
fn quantified_bv_nested_assertions_and_resets_keep_answers_scoped() {
    for (body, answer) in [
        ("(not (exists ((y (_ BitVec 4))) (= y x)))", "unsat"),
        (
            "(let ((p true)) (or p (forall ((y (_ BitVec 4))) (= y x))))",
            "sat",
        ),
        (
            "(! (forall ((y (_ BitVec 4))) (= y x)) :named quant)",
            "unsat",
        ),
        ("(forall ((p Bool)) p)", "unsat"),
    ] {
        let script = format!(
            "(set-logic BV)(declare-const x (_ BitVec 4))
            (assert {body})(check-sat)
            (reset-assertions)(check-sat)(assert false)(check-sat)
            (reset)(set-logic BV)(check-sat)"
        );
        let output = transcript(&script, &[]);
        assert!(output.status.success(), "{body}: {output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            format!("{answer}\nsat\nunsat\nsat\n"),
            "{body}"
        );
    }
}

#[test]
fn quantified_bv_sat_exposes_a_model_and_refuses_an_unsat_core() {
    for request in ["(get-model)", "(get-unsat-core)"] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic BV)
            (assert (forall ((x (_ BitVec 4))) (= x x)))(check-sat){request}"
            ),
            &[],
        );
        let stdout = String::from_utf8(output.stdout).unwrap();
        let response = stdout.strip_prefix("sat\n").unwrap();
        if request == "(get-model)" {
            assert!(
                response.starts_with('(') && !response.starts_with("(error "),
                "{stdout}"
            );
        } else {
            assert!(
                response.starts_with("(error ") || response == "unsupported\n",
                "{stdout}"
            );
        }
    }
}

#[test]
fn wide_quantified_bv_sat_exposes_a_model_and_refuses_an_unsat_core() {
    for request in ["(get-model)", "(get-unsat-core)"] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic BV)(assert (forall ((x (_ BitVec 13))) (= x x)))
                (check-sat){request}"
            ),
            &[],
        );
        let stdout = String::from_utf8(output.stdout).unwrap();
        let response = stdout.strip_prefix("sat\n").unwrap();
        if request == "(get-model)" {
            assert!(
                response.starts_with('(') && !response.starts_with("(error "),
                "{stdout}"
            );
        } else {
            assert!(
                response.starts_with("(error ") || response == "unsupported\n",
                "{stdout}"
            );
        }
    }
}

#[test]
fn bv_capture_and_proof_export_remain_refused() {
    let output = transcript("(set-logic BV)(check-sat)", &["--capture-cli"]);
    assert!(!output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let refusal: String = b"unsupported bit-vector capture"
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert!(stdout.contains(&refusal), "{stdout}");
    assert!(stdout.contains("end\tincomplete"), "{stdout}");
    assert!(!stdout.lines().any(|line| matches!(line, "sat" | "unsat")));

    let output = transcript("(set-logic BV)(exit)", &["--proofs"]);
    assert!(!output.status.success(), "{output:?}");
    if cfg!(feature = "proofs") {
        assert!(String::from_utf8_lossy(&output.stdout).contains("UnsupportedProofLogic(Bv)"));
    }
}

#[test]
fn quoted_quantifier_names_do_not_withhold_ground_assertions() {
    for script in [
        "(set-logic BV)(declare-const |forall| Bool)
        (declare-const |exists| Bool)(assert (and |forall| |exists|))(check-sat)",
        "(set-logic BV)(define-fun |forall| ((p Bool)) Bool p)
        (define-fun |exists| ((p Bool)) Bool p)
        (assert (and (|forall| true) (|exists| true)))(check-sat)",
    ] {
        let output = transcript(script, &[]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"sat\n");
    }
}

#[test]
fn quantified_bv_core_keeps_the_original_ground_constraint() {
    let output = transcript(
        "(set-option :produce-unsat-cores true)(set-logic BV)
        (declare-const c (_ BitVec 8))
        (assert (! (= c #x00) :named a))
        (assert (! (forall ((x (_ BitVec 8))) (=> (= x c) (= x #x01))) :named b))
        (check-sat)(get-unsat-core)",
        &[],
    );
    #[cfg(feature = "certify")]
    {
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"unsat\n(a b)\n");
    }
    #[cfg(not(feature = "certify"))]
    {
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"unsupported\nunsat\nunsupported\n");
    }
    let output = transcript(
        "(set-option :produce-models true)(set-logic BV)(declare-const c (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8))) (=> (= x c) (= x #x01))))
        (check-sat)(get-model)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(text.contains("#b00000001"), "{text}");
}
