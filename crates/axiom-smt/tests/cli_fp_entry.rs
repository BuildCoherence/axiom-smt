use std::io::Write;
use std::process::{Command, Output, Stdio};

const LOGICS: [&str; 14] = [
    "ABVFP",
    "BVFP",
    "BVFPLRA",
    "FP",
    "FPLRA",
    "QF_ABVFP",
    "QF_ABVFPLRA",
    "QF_AUFBVFP",
    "QF_BVFP",
    "QF_BVFPLRA",
    "QF_FP",
    "QF_FPLRA",
    "QF_UFFP",
    "QF_UFFPDTNIRA",
];

fn run(script: &str, args: &[&str]) -> Output {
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
        .write_all(script.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn fp_literal_false_and_empty_single_query_fixtures() {
    for logic in LOGICS {
        for (assertion, answer) in [("(assert false)", "unsat\n"), ("", "sat\n")] {
            let out = run(
                &format!("(set-logic {logic}){assertion}(check-sat)"),
                &["--competition=single-query"],
            );
            assert!(out.status.success(), "{logic}: {out:?}");
            assert_eq!(out.stdout, answer.as_bytes(), "{logic}: {out:?}");
            assert!(out.stderr.is_empty(), "{logic}: {out:?}");
        }
    }
}

#[test]
fn fp_literal_false_needs_no_floating_point_reasoning() {
    for assertion in [
        "(fp.isZero x)",
        "(fp.isNaN (fp.rem x x))",
        "(forall ((y Float32)) (fp.eq y y))",
    ] {
        let out = run(
            &format!("(set-logic FP)(declare-fun x () Float32)(assert {assertion})(assert false)(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"unsat\n", "{out:?}");
    }
}

#[test]
fn fp_literal_false_uses_only_live_assertions() {
    for args in [vec![], vec!["--competition=incremental"]] {
        let out = run(
            "(set-logic QF_FP)(declare-fun x () (_ FloatingPoint 3 3))(assert (fp.isZero x))(check-sat)(push 1)(assert false)(check-sat)(push 1)(check-sat)(pop 1)(check-sat)(pop 1)(check-sat)",
            &args,
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"sat\nunsat\nunsat\nunsat\nsat\n", "{out:?}");
    }
    let out = run(
        "(set-logic QF_FP)(push 1)(assert false)(pop 1)(check-sat)",
        &["--competition=incremental"],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n", "{out:?}");
    let out = run(
        "(set-logic QF_FP)(assert false)(reset-assertions)(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n", "{out:?}");
}

#[test]
fn fp_nonliteral_refutations_keep_unsupported_wrappers_unknown() {
    for (assertion, expected) in [
        ("(! false :named contradiction)", "unknown\n"),
        ("(let ((p false)) p)", "unknown\n"),
        ("(not true)", "unknown\n"),
        ("(and true false)", "unknown\n"),
        ("(fp.eq (_ NaN 3 3) (_ NaN 3 3))", "unsat\n"),
    ] {
        let out = run(
            &format!("(set-logic QF_FP)(assert {assertion})(check-sat)"),
            &[],
        );
        assert!(out.status.success(), "{assertion}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{assertion}: {out:?}");
        assert!(out.stderr.is_empty(), "{assertion}: {out:?}");
    }
}

#[test]
fn fp_refutations_prune_only_unreferenced_declarations() {
    let unused = "(declare-sort U 0)(declare-datatype D ((make (field U))))(declare-fun f (U) U)(define-fun unused ((u U)) U (f u))";
    let floating = "(declare-const x Float32)(assert (fp.isNaN x))";
    for (source, expected) in [
        (
            format!("{unused}{floating}(assert (not (fp.isNaN x)))(check-sat)"),
            "unsat\n",
        ),
        (format!("{unused}{floating}(check-sat)"), "unknown\n"),
        (
            "(declare-sort U 0)(declare-const n Float64)(declare-const d Float64)(assert (and (not (fp.isNaN n)) (not (fp.isInfinite n)) (not (fp.isNaN d)) (not (fp.isInfinite d)) (fp.geq (fp.abs d) ((_ to_fp 11 53) #x3ff0000000000000)) (or (fp.isNaN (fp.div RNE n d)) (fp.isInfinite (fp.div RNE n d)))))(check-sat)".to_owned(),
            "unsat\n",
        ),
        (
            format!("(declare-sort U 0)(declare-datatypes ((D 0) (E 0)) (((makeD (fieldD U))) ((makeE (fieldE U))))){floating}(assert (not (fp.isNaN x)))(check-sat)"),
            "unsat\n",
        ),
        (
            format!("(declare-datatypes ((D 0)) ()){floating}(assert (not (fp.isNaN x)))(check-sat)"),
            "unknown\n",
        ),
        (
            format!("{unused}(declare-const u U){floating}(assert (= (field (make u)) u))(assert (not (fp.isNaN x)))(check-sat)"),
            "unknown\n",
        ),
        (
            "(declare-sort U 0)(define-sort F () Float32)(declare-const x F)(define-fun isN ((q F)) Bool (fp.isNaN q))(define-fun |my flag| () Bool (isN x))(assert |my flag|)(assert (not |my flag|))(check-sat)".to_owned(),
            "unsat\n",
        ),
        (
            format!("{unused}{floating}(push 1)(assert (not (fp.isNaN x)))(check-sat)(pop 1)(check-sat)"),
            "unsat\nunknown\n",
        ),
    ] {
        let out = run(
            &format!("(set-logic QF_UFFPDTNIRA){source}"),
            &[],
        );
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{source}: {out:?}");
        assert!(out.stderr.is_empty(), "{source}: {out:?}");
    }
}

#[test]
fn fp_false_names_do_not_supply_a_literal_refutation() {
    for (source, expected) in [
        ("(declare-const false Bool)(assert false)", "unknown\n"),
        ("(define-fun false () Bool true)(assert false)", "unknown\n"),
        ("(declare-const |false| Bool)(assert |false|)", "unknown\n"),
        ("(assert (let ((false true)) false))", "sat\n"),
        ("(assert (or true false))", "sat\n"),
        (
            "(push 1)(define-fun false () Bool true)(pop 1)(assert true)",
            "sat\n",
        ),
    ] {
        let out = run(&format!("(set-logic QF_FP){source}(check-sat)"), &[]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, expected.as_bytes(), "{source}: {out:?}");
    }
    let out = run(
        "(set-logic QF_FP)(assert (! true :named false))(assert false)(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_ne!(out.stdout, b"unsat\n", "{out:?}");
    let out = run(
        "(set-option :global-declarations true)(set-logic QF_FP)(push 1)(declare-const false Bool)(pop 1)(assert false)(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"unknown\n", "{out:?}");
}

#[test]
fn fp_literal_false_after_another_false_root_is_checked() {
    let out = run(
        "(set-logic QF_FP)(assert (let ((p false)) p))(assert false)(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"unsat\n", "{out:?}");
}

#[test]
fn fp_bound_false_values_are_not_boolean_literals() {
    for source in [
        "(define-fun false () Bool false)(assert false)",
        "(assert (! false :named false))(assert false)",
    ] {
        let out = run(&format!("(set-logic QF_FP){source}(check-sat)"), &[]);
        assert!(out.status.success(), "{source}: {out:?}");
        assert_eq!(out.stdout, b"unknown\n", "{source}: {out:?}");
    }
    let out = run(
        "(set-option :global-declarations true)(set-logic QF_FP)(push 1)(define-fun false () Bool false)(pop 1)(assert false)(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"unknown\n", "{out:?}");
}

#[test]
fn fp_literal_false_refuses_malformed_declarations() {
    for command in [
        "(declare-const)",
        "(declare-const x)",
        "(declare-fun x)",
        "(declare-fun x ())",
        "(declare-fun x Bool Bool)",
        "(declare-sort)",
        "(define-sort T ())",
        "(define-fun f () Bool)",
    ] {
        let out = run(
            &format!("(set-logic QF_FP){command}(assert false)(check-sat)(reset)(set-logic QF_FP)(check-sat)"),
            &[],
        );
        assert!(out.status.success(), "{command}: {out:?}");
        assert_eq!(out.stdout, b"unknown\nsat\n", "{command}: {out:?}");
    }
}
