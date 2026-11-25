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

fn statuses(output: &Output) -> Vec<&'static str> {
    output
        .stdout
        .split(|byte| *byte == b'\n')
        .filter_map(|line| match line {
            b"sat" => Some("sat"),
            b"unsat" => Some("unsat"),
            b"unknown" => Some("unknown"),
            _ => None,
        })
        .collect()
}

fn checked(script: &str, expected: &str) {
    for args in [&[][..], &["--competition=single-query"][..]] {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(statuses(&output), [expected], "{output:?}");
    }
}

fn refused(script: &str) {
    let output = transcript(script, &["--competition=single-query"]);
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(statuses(&output).is_empty(), "{output:?}");
    assert!(output.stdout.starts_with(b"(error "), "{output:?}");
}

#[test]
fn an_ordinary_array_argument_function_never_inherits_select_store_roles() {
    let output = transcript(
        "(set-logic AUFBV)(define-sort A () (Array (_ BitVec 2) (_ BitVec 2)))
        (declare-fun sel (A (_ BitVec 2)) (_ BitVec 2))(declare-fun a () A)
        (assert (forall ((x (_ BitVec 2)))
            (not (= (sel (store a x x) x) x))))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(statuses(&output), ["unknown"], "{output:?}");
}

#[test]
fn scalar_instances_publish_checked_uf_and_array_ground_refutations() {
    for logic in ["UFBV", "AUFBV"] {
        checked(
            &format!(
                "(set-logic {logic})
            (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
            (assert (= (f #x01) #x01))
            (assert (forall ((x (_ BitVec 8)))
                (=> (= x #x01) (= (f x) #x00))))(check-sat)"
            ),
            "unsat",
        );
    }
    checked(
        "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 3) (_ BitVec 3)))
        (assert (forall ((i (_ BitVec 3)))
            (not (= (select (store a i i) i) i))))(check-sat)",
        "unsat",
    );
}

#[test]
fn abv_and_array_quantifier_domains_follow_their_admission() {
    if cfg!(feature = "certify") {
        for (args, expected) in [
            (&[][..], "unknown"),
            (&["--competition=single-query"][..], "sat"),
        ] {
            let output = transcript("(set-logic ABV)(check-sat)", args);
            assert!(output.status.success(), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(statuses(&output), [expected], "{output:?}");
        }
    } else {
        refused("(set-logic ABV)(check-sat)");
    }
    for source in [
        "(assert (forall ((a (Array (_ BitVec 1) (_ BitVec 1))))
            (= (select a #b0) (select a #b1))))",
        "(declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
            (assert (= (select b #b0) (select b #b1)))
            (assert (forall ((a (Array (_ BitVec 1) (_ BitVec 1))))
                (= (select a #b0) (select b #b0))))",
        "(assert (forall ((a (Array (_ BitVec 6) (_ BitVec 1))))
            (= (select a #b000000) #b0)))",
    ] {
        refused(&format!("(set-logic AUFBV){source}(check-sat)"));
    }
}

#[test]
fn array_equality_obeys_extensional_store_identity() {
    checked(
        "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))
        (assert (exists ((x (_ BitVec 2)))
            (not (= a (store a x (select a x))))))(check-sat)",
        "unsat",
    );
    checked(
        "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
        (assert (= (select b #b0) #b1))(assert (= (select b #b1) #b1))
        (assert (forall ((x (_ BitVec 1))) (= (select a x) #b1)))
        (assert (not (= a b)))(check-sat)",
        "unsat",
    );
}

#[test]
fn scalar_array_distinct_and_ite_remain_incomplete() {
    checked(
        "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-fun b () (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-fun p () Bool)(assert (= a b))
        (assert (forall ((x (_ BitVec 1)))
            (distinct (ite p a b) (store a x (select a x)))))(check-sat)",
        "unknown",
    );
}

#[test]
fn original_roots_reject_inconsistent_function_and_array_values() {
    for source in [
        "(set-logic AUFBV)
            (declare-fun a () (Array (_ BitVec 4) (_ BitVec 4)))
            (assert (forall ((x (_ BitVec 4))) (= (select a x) x)))
            (assert (= (select a #x5) #x6))",
        "(set-logic UFBV)(declare-fun f ((_ BitVec 3)) (_ BitVec 3))
            (assert (forall ((x (_ BitVec 3))) (= (f x) (bvadd x #b001))))
            (assert (= (f #b011) #b000))",
    ] {
        let output = transcript(
            &format!("{source}(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let answers = statuses(&output);
        assert_eq!(answers.len(), 1, "{output:?}");
        assert_ne!(answers[0], "sat", "{output:?}");
    }
}

#[test]
fn quantified_models_print_the_defaults_used_by_off_row_values() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2))) (= x x)))
        (check-sat)(get-value ((f #b11) (select a #b11)))(get-model)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines[0], "sat");
    assert_eq!(lines[1], "(((f #b11) #b00) ((select a #b11) #b00))");
    let function = lines
        .iter()
        .find(|line| line.contains("(define-fun |f|"))
        .unwrap();
    assert!(function.ends_with("#b00)"), "{text}");
    let array = lines
        .iter()
        .find(|line| line.contains("(define-fun |a|"))
        .unwrap();
    assert!(
        array.contains("((as const (Array (_ BitVec 2) (_ BitVec 2))) #b00)"),
        "{text}"
    );
}

#[test]
fn nested_scalar_witnesses_never_claim_a_false_uf_refutation() {
    let output = transcript(
        "(set-logic UFBV)
        (declare-fun f ((_ BitVec 4)) (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4)))
            (exists ((y (_ BitVec 4))) (= (f y) x))))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let answers = statuses(&output);
    assert_eq!(answers.len(), 1, "{output:?}");
    assert_ne!(answers[0], "unsat", "{output:?}");
    for source in [
        "(declare-fun b () (Array (_ BitVec 2) (_ BitVec 2)))
            (assert (exists ((a (Array (_ BitVec 2) (_ BitVec 2))))
                (and (not (= a b)) (= (select a #b00) (select b #b00)))))",
        "(assert (forall ((i (_ BitVec 2)))
            (exists ((a (Array (_ BitVec 2) (_ BitVec 2)))) (= (select a #b00) i))))",
    ] {
        refused(&format!("(set-logic AUFBV){source}(check-sat)"));
    }
}

#[test]
fn quantified_polarity_survives_negation_and_boolean_equality() {
    checked(
        "(set-logic UFBV)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (declare-fun p () Bool)(assert (= (f #b01) #b01))
        (assert (= p (forall ((x (_ BitVec 2))) (= (f x) #b00))))(check-sat)",
        "sat",
    );
    refused(
        "(set-logic AUFBV)
        (declare-fun b () (Array (_ BitVec 2) (_ BitVec 2)))
        (assert (= (select b #b00) #b01))
        (assert (not (forall ((a (Array (_ BitVec 2) (_ BitVec 2))))
            (not (= (select a #b00) #b01)))))(check-sat)",
    );
}

#[test]
fn binder_only_array_roles_never_supply_a_false_model() {
    refused(
        "(set-logic AUFBV)
        (assert (forall ((a (Array (_ BitVec 1) (_ BitVec 1))))
            (= (select (store a #b0 #b1) #b0) #b0)))(check-sat)",
    );
}

#[test]
fn array_argument_congruence_remains_incomplete() {
    let output = transcript(
        "(set-logic AUFBV)
        (declare-fun a () (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-fun f ((Array (_ BitVec 1) (_ BitVec 1))) Bool)
        (assert (forall ((x (_ BitVec 1))) (= (f a) (f a))))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(statuses(&output), ["unknown"], "{output:?}");
}

#[cfg(feature = "certify")]
#[test]
fn mixed_quantified_core_keeps_both_original_constraints() {
    for logic in ["UFBV", "AUFBV"] {
        let output = transcript(
            &format!(
                "(set-option :produce-unsat-cores true)(set-logic {logic})
            (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (assert (! (= (f #b00) #b01) :named a))
            (assert (! (forall ((x (_ BitVec 2)))
                (=> (= x #b00) (= (f x) #b00))) :named b))
            (check-sat)(get-unsat-core)"
            ),
            &[],
        );
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(output.stdout, b"unsat\n(a b)\n");
    }
}

#[test]
fn popped_function_and_array_sorts_do_not_alias_recreated_declarations() {
    for logic in ["UFBV", "AUFBV"] {
        let output = transcript(
            &format!(
                "(set-logic {logic})(push 1)
            (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (assert (forall ((x (_ BitVec 2))) (not (= (f x) (f x)))))
            (check-sat)(pop 1)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (assert (forall ((x (_ BitVec 2))) (= (f x) (f x))))(check-sat)"
            ),
            &[],
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(statuses(&output), ["unsat", "sat"], "{output:?}");
    }
    let output = transcript(
        "(set-logic AUFBV)(push 1)
        (define-sort A () (Array (_ BitVec 2) (_ BitVec 2)))(declare-fun a () A)
        (assert (forall ((i (_ BitVec 2)))
            (not (= (select (store a i i) i) i))))(check-sat)(pop 1)
        (define-sort A () (Array (_ BitVec 2) (_ BitVec 2)))(declare-fun a () A)
        (assert (forall ((i (_ BitVec 2)))
            (= (select (store a i i) i) i)))(check-sat)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(statuses(&output), ["unsat", "sat"], "{output:?}");
}
