use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(source: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn incremental_array_models_are_rechecked_after_push_and_pop() {
    for logic in ["QF_AUFLIA", "QF_ALIA"] {
        let output = run(
            &format!(
                "(set-logic {logic})(declare-fun a () (Array Int Int))\
             (assert (= (select a 0) 0))(check-sat)\
             (push 1)(assert (= (select a 0) 1))(check-sat)\
             (pop 1)(check-sat)"
            ),
            &["--competition=incremental"],
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            std::str::from_utf8(&output.stdout).unwrap(),
            "sat\nunsat\nsat\n"
        );
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[test]
fn ordinary_array_models_keep_fresh_model_selection() {
    for logic in ["QF_AUFLIA", "QF_ALIA"] {
        let output = run(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
             (declare-fun a () (Array Int Int))(declare-fun x () Int)(push 1)\
             (assert (= x 7))(assert (= (select a 0) x))(check-sat)(pop 1)(check-sat)\
             (get-value (x))"
            ),
            &[],
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            std::str::from_utf8(&output.stdout).unwrap(),
            "sat\nsat\n((x 0))\n"
        );
    }
}

#[test]
fn incremental_array_models_do_not_enable_model_artifacts() {
    let output = run(
        "(set-logic QF_AUFLIA)(declare-fun a () (Array Int Int))(declare-fun x () Int)\
         (check-sat)(get-value (x))",
        &["--competition=incremental"],
    );
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(
        std::str::from_utf8(&output.stdout).unwrap(),
        "sat\n(error \"command failed\")\n"
    );
}
