use std::io::Write;
use std::process::{Command, Output, Stdio};

fn transcript(script: &str, arguments: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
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

#[test]
fn boolean_distinct_shapes_publish_correct_answers() {
    for logic in ["QF_BV", "QF_UFBV", "QF_ABV"] {
        for (term, expected) in [
            ("(distinct p q)", "sat"),
            ("(distinct p p)", "unsat"),
            ("(not (distinct p p))", "sat"),
            ("(distinct p q r)", "unsat"),
            ("(not (distinct p q r))", "sat"),
            ("(ite (distinct p q) true false)", "sat"),
            ("(ite (distinct p q r) false true)", "sat"),
            ("(ite p (not (distinct q r)) (distinct q r))", "sat"),
            ("(different p q)", "sat"),
            ("(different p p)", "unsat"),
            ("(not (different3 p q r))", "sat"),
            ("(different3 p q r)", "unsat"),
        ] {
            let script = format!(
                "(set-logic {logic})
                 (declare-fun p () Bool)(declare-fun q () Bool)(declare-fun r () Bool)
                 (define-fun different ((a Bool) (b Bool)) Bool (distinct a b))
                 (define-fun different3 ((a Bool) (b Bool) (c Bool)) Bool (distinct a b c))
                 (assert {term})(check-sat)"
            );
            for arguments in [
                &[][..],
                &["--competition=single-query"][..],
                &["--competition=incremental"][..],
            ] {
                let output = transcript(&script, arguments);
                assert!(
                    output.status.success(),
                    "{logic}, {term}, {arguments:?}: {output:?}"
                );
                assert_eq!(
                    output.stdout,
                    format!("{expected}\n").as_bytes(),
                    "{logic}, {term}, {arguments:?}"
                );
                assert!(output.stderr.is_empty(), "{output:?}");
            }
        }
    }
}

#[test]
fn boolean_distinct_model_values_are_pairwise() {
    for logic in ["QF_BV", "QF_UFBV", "QF_ABV"] {
        let script = format!(
            "(set-option :produce-models true)(set-logic {logic})
             (declare-const p Bool)(declare-const q Bool)(declare-const r Bool)
             (assert p)(assert (not q))(check-sat)
             (get-value ((distinct p q) (distinct p p) (distinct p q r)
                         (distinct p q r p)))"
        );
        let output = transcript(&script, &[]);
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(
            output.stdout,
            b"sat\n(((distinct p q) true) ((distinct p p) false) ((distinct p q r) false) ((distinct p q r p) false))\n",
            "{logic}"
        );
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[test]
fn admitted_bv_scripts_return_checked_answers_and_reset_to_uf() {
    let script = "(set-logic QF_BV)
        (define-sort Word () (_ BitVec 8))
        (declare-const x Word)
        (declare-const p Bool)
        (define-fun extend ((v Word)) (_ BitVec 16) ((_ zero_extend 8) v))
        (assert (= ((_ extract 7 0) (extend x)) x))
        (assert (= ((_ repeat 2) #x0f) (concat #b00001111 (_ bv15 8))))
        (assert (bvuaddo #xff (_ bv1 8)))
        (assert (bvslt ((_ rotate_left 1) x) ((_ rotate_right 2) x)))
        (check-sat)
        (push 1)(assert false)(check-sat)(pop 1)
        (check-sat-assuming (p (not p)))
        (reset)(set-logic QF_UF)(assert false)(check-sat)(exit)";
    let output = transcript(script, &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"sat\nunsat\nunsat\nunsat\n");
    assert!(output.stderr.is_empty());
    let empty = transcript("(set-logic QF_BV)(check-sat)(assert false)(check-sat)", &[]);
    assert!(empty.status.success(), "{empty:?}");
    assert_eq!(empty.stdout, b"sat\nunsat\n");
}

#[test]
fn invalid_bv_commands_recover_without_installing_bad_symbols_or_assertions() {
    let script = "(set-logic QF_BV)(declare-const x (_ BitVec 8))
        (declare-const bad (_ BitVec 0))
        (declare-const bad (_ BitVec 8))
        (assert ((_ extract 8 0) x))
        (assert (= (bv2nat x) 0))
        (assert (= (bvadd x #b1) x))
        (declare-fun fun ((_ BitVec 8)) Bool)
        (assert (= ((_ zero_extend 4294967295) x) x))
        (assert (= bad #xff))(check-sat)";
    let output = transcript(script, &[]);
    assert!(!output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        stdout
            .lines()
            .filter(|line| line.starts_with("(error"))
            .count(),
        6,
        "{stdout}"
    );
    assert!(stdout.ends_with("sat\n"), "{stdout}");
    assert!(
        !stdout
            .lines()
            .any(|line| matches!(line, "unknown" | "unsat")),
        "{stdout}"
    );
}

#[test]
fn unsupported_bv_operator_is_refused_before_competition_can_answer() {
    for term in [
        "(bv2nat x)",
        "((_ int2bv 8) 1)",
        "((_ rotate 1) x)",
        "(bvunknown x)",
    ] {
        let script = format!(
            "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= {term} x))(check-sat)"
        );
        let output = transcript(&script, &["--competition"]);
        assert!(!output.status.success(), "{term}: {output:?}");
        assert_eq!(
            output.stdout, b"(error \"command failed\")\n",
            "{term}: {output:?}"
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn competition_track_queries_publish_checked_bv_models() {
    for track in ["single-query", "parallel", "incremental"] {
        let incremental = track == "incremental";
        let prefix = if incremental { "true" } else { "false" };
        let script = format!("(set-option :print-success {prefix})(set-logic QF_BV)(declare-fun x () (_ BitVec 8))(assert (= x #x01))(check-sat){}", if incremental { "(exit)" } else { "" });
        let output = transcript(&script, &[&format!("--competition={track}")]);
        assert!(output.status.success(), "{track}: {output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        let statuses: Vec<_> = stdout
            .lines()
            .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
            .collect();
        assert_eq!(statuses, vec!["sat"], "{track}: {stdout}");
        assert!(output.stderr.is_empty());
    }
    let output = transcript("(set-option :print-success false)(set-option :produce-models true)(set-logic QF_BV)(check-sat)(get-model)", &["--competition=model-validation"]);
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("sat\n("), "{stdout}");
    assert!(stdout.ends_with(")\n"), "{stdout}");
    assert!(output.stderr.is_empty());
}

#[test]
fn bv_capture_remains_explicitly_unsupported() {
    let output = transcript("(set-logic QF_BV)(check-sat)", &["--capture-cli"]);
    assert!(!output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let encoded: String = b"unsupported bit-vector capture"
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert!(stdout.contains(&encoded), "{stdout}");
    assert!(stdout.contains("end\tincomplete"), "{stdout}");
    assert!(
        !stdout.lines().any(|line| matches!(line, "sat" | "unsat")),
        "{stdout}"
    );
}

#[cfg(feature = "proofs")]
#[test]
fn bv_proof_mode_names_unsupported_proof_logic_before_any_bv_query() {
    let output = transcript("(set-logic QF_BV)(exit)", &["--proofs"]);
    assert!(!output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("UnsupportedProofLogic(QfBv)"), "{stdout}");
    assert!(
        !stdout.lines().any(|line| matches!(line, "sat" | "unsat")),
        "{stdout}"
    );
    let competition = transcript(
        "(set-logic QF_BV)(check-sat)",
        &["--proofs", "--competition"],
    );
    assert_eq!(competition.stdout, b"(error \"command failed\")\n");
    assert!(!competition.status.success());
}
