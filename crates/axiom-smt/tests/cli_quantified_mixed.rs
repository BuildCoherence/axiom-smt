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

#[cfg(feature = "certify")]
#[test]
fn quantified_abv_checks_finite_array_witnesses() {
    let declarations = "(set-logic ABV)
        (declare-fun a () (Array (_ BitVec 2) (_ BitVec 1)))
        (declare-fun b () (Array (_ BitVec 2) (_ BitVec 1)))
        (declare-fun i () (_ BitVec 2))
        (assert (not (exists ((v (_ BitVec 1))) (= (store a i v) b))))";
    for (extra, expected) in [("", &b"sat\n"[..]), ("(assert (= a b))", &b"unsat\n"[..])] {
        let output = transcript(
            &format!("{declarations}{extra}(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(output.stdout, expected, "{output:?}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_abv_incomplete_replay_never_publishes_a_partial_model() {
    let output = transcript(
        "(set-logic ABV)(assert true)
         (assert (exists ((v (_ BitVec 1))) (= v #b00)))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"unknown\n", "{output:?}");
}

#[test]
fn mixed_quantified_blocks_combine_distinct_symbolic_constants() {
    for logic in ["UFBV", "AUFBV"] {
        for unused in ["", "(unused Bool)"] {
            let output = transcript(
                &format!(
                    "(set-logic {logic})
                    (declare-fun left () (_ BitVec 32))
                    (declare-fun right () (_ BitVec 32))
                    (assert (distinct left right))
                    (assert (forall ({unused} (x (_ BitVec 32)) (y (_ BitVec 32)))
                        (not (and (= x left) (= y right)))))(check-sat)"
                ),
                &["--competition=single-query"],
            );
            assert!(output.status.success(), "{logic}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic}: {output:?}");
            assert_eq!(output.stdout, b"unsat\n", "{logic}: {output:?}");
        }
    }
}

#[test]
fn mixed_quantified_blocks_permute_four_symbolic_constants() {
    let output = transcript(
        "(set-logic UFBV)
        (declare-fun a () (_ BitVec 32))(declare-fun b () (_ BitVec 32))
        (declare-fun c () (_ BitVec 32))(declare-fun d () (_ BitVec 32))
        (assert (and (distinct a b) (distinct a c) (distinct a d)
                     (distinct b c) (distinct b d) (distinct c d)))
        (assert (forall ((w (_ BitVec 32)) (x (_ BitVec 32))
                         (y (_ BitVec 32)) (z (_ BitVec 32)))
            (not (and (= w d) (= x c) (= y b) (= z a)))))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n", "{output:?}");
}

#[test]
fn mixed_quantified_unknown_has_no_model() {
    for logic in ["UFBV", "AUFBV"] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})
                (declare-sort U 0)
                (declare-fun f (U) U)
                (assert (forall ((x U)) (distinct (f x) x)))
                (check-sat)(get-model)"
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
