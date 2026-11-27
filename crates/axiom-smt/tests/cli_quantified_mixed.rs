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
fn mixed_quantified_scripts_publish_checked_answers_across_scopes() {
    for logic in ["UFBV", "AUFBV"] {
        let script = format!(
            "(set-logic {logic})
            (define-sort Word () (_ BitVec 3))
            (declare-fun f (Word) Word)
            (define-fun same ((y Word)) Bool
                (forall ((x Word)) (= (f (bvadd x y)) (f (bvadd x y)))))
            (push 1)(assert (same #b000))(check-sat)
            (assert false)(check-sat)(pop 1)(check-sat)
            (reset-assertions)(check-sat)
            (reset)(set-logic {logic})(check-sat)"
        );
        for args in [&[][..], &["--competition"][..]] {
            let output = transcript(&script, args);
            assert!(output.status.success(), "{logic}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic}: {output:?}");
            assert_eq!(output.stdout, b"sat\nunsat\nsat\nsat\nsat\n");
        }
    }
}

#[test]
fn mixed_quantified_arrays_and_functions_are_judged() {
    let script = "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 3) (_ BitVec 5)))
        (declare-fun f ((_ BitVec 3)) (_ BitVec 5))
        (assert (forall ((i (_ BitVec 3)))
            (= (select (store a i (f i)) i) (f i))))
        (check-sat)";
    let output = transcript(script, &["--competition=single-query"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"sat\n");
}

#[test]
fn mixed_quantified_unknown_has_no_model() {
    for logic in ["UFBV", "AUFBV"] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})
                (assert (forall ((p (_ BitVec 32))) (= p p)))(check-sat)(get-model)"
            ),
            &["--competition"],
        );
        assert!(!output.status.success(), "{logic}: {output:?}");
        assert!(output.stderr.is_empty(), "{logic}: {output:?}");
        assert!(
            output.stdout.starts_with(b"unknown\n(error "),
            "{logic}: {output:?}"
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(!text.contains("define-fun"), "{text}");
    }
}

#[test]
fn mixed_quantified_array_binders_and_ill_typed_applications_are_refused() {
    for script in [
        "(set-logic AUFBV)(assert (forall ((a (Array (_ BitVec 3) (_ BitVec 5)))) (= a a)))(check-sat)",
        "(set-logic UFBV)(declare-fun f ((_ BitVec 3)) Bool)(assert (forall ((x (_ BitVec 5))) (f x)))(check-sat)",
    ] {
        let output = transcript(script, &["--competition"]);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(output.stdout.starts_with(b"(error "), "{output:?}");
        assert!(!output.stdout.windows(8).any(|window| window == b"unknown\n"));
    }
}
