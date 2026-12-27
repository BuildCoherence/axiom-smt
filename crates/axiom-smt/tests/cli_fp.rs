use std::io::Write;
use std::process::{Command, Output, Stdio};

#[test]
fn fp_integer_conversions_round_before_range_and_restore_scopes() {
    let script = "(set-option :produce-models true)(set-logic QF_BVFP)(declare-const x Float32)(assert (fp.eq x ((_ to_fp 8 24) #xc0200000)))(assert (= ((_ fp.to_sbv 8) RNE x) #xfe))(assert (= ((_ fp.to_sbv 8) RNA x) #xfd))(assert (= (bvsrem #xf9 #x02) #xff))(assert (= (bvsmod #x07 #xfe) #xff))(assert (= (bvadd #x01 #x02 #x03) #x06))(check-sat)(get-value (((_ fp.to_sbv 8) RNE x)))(push 1)(assert (= ((_ fp.to_ubv 8) RTZ (_ NaN 8 24)) #x00))(check-sat)(pop 1)(check-sat)";
    let out = run(script, &[]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(text.contains("(_ bv254 8)"), "{text}");
    assert!(text.ends_with("unknown\nsat\n"), "{text}");
}

#[test]
fn fp_fma_route_models_values_and_checked_unsat() {
    for mode in ["RNE", "RNA", "RTP", "RTN", "RTZ"] {
        let script = format!("(set-option :produce-models true)(set-logic QF_FP)(declare-const r Float32)(declare-const mode RoundingMode)(assert (= mode {mode}))(assert (= r (fp.fma mode ((_ to_fp 8 24) #x3f800001) ((_ to_fp 8 24) #x3f7ffffe) ((_ to_fp 8 24) #xbf800000))))(check-sat)(get-model)(get-value (r (fp.fma mode ((_ to_fp 8 24) #x3f800001) ((_ to_fp 8 24) #x3f7ffffe) ((_ to_fp 8 24) #xbf800000))))(push 1)(assert (fp.isZero r))(check-sat)");
        let out = run(&script, &[]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        assert!(text.starts_with("sat\n"), "{text}");
        assert!(text.contains("define-fun |r|"), "{text}");
        assert!(
            text.contains("(fp #b1 #b01010001 #b00000000000000000000000)"),
            "{text}"
        );
        assert!(text.ends_with("unsat\n"), "{text}");
    }
    let out = run(
        "(set-logic QF_FP)(declare-fun x () Float32)(assert (= x (fp.fma RNE x x x)))(check-sat)",
        &["--competition=single-query"],
    );
    assert!(out.status.success());
    assert_eq!(out.stdout, b"sat\n");
    assert!(out.stderr.is_empty());
}

#[test]
fn quantified_fp_witnesses_models_values_and_scopes() {
    for logic in ["FP", "BVFP", "ABVFP", "BVFPLRA", "FPLRA"] {
        let out = run(&format!("(set-option :produce-models true)(set-logic {logic})(define-sort F () (_ FloatingPoint 3 3))(declare-const |@fp-witness0| Bool)(declare-const y F)(assert (not |@fp-witness0|))(assert (exists ((x F)) (and (fp.isZero x) (= y x))))(check-sat)(get-model)(get-value (y |@fp-witness0|))(push 1)(assert (forall ((x F)) (fp.isZero x)))(check-sat)(pop 1)(check-sat)"), &[]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        assert!(text.starts_with("sat\n"), "{text}");
        assert!(
            text.contains("define-fun |@fp-witness0| () Bool false"),
            "{text}"
        );
        assert!(!text.contains("|@fp-witness1|"), "{text}");
        assert!(text.contains("(|@fp-witness0| false)"), "{text}");
        assert!(text.ends_with("unsat\nsat\n"), "{text}");
    }
    let out = run("(set-logic BVFPLRA)(assert (exists ((r Real) (f (_ FloatingPoint 3 3)) (m RoundingMode)) (and (= r 1.5) (= m RNA) (= f ((_ to_fp 3 3) m r)) (fp.isNormal f))))(check-sat)", &[]);
    assert_eq!(out.stdout, b"sat\n", "{out:?}");
}

#[test]
fn quantified_fp_normalized_polarity_and_local_shadowing() {
    for assertion in [
        "(not (forall ((x Bool)) x))",
        "(=> (forall ((x Bool)) x) false)",
        "(exists ((x Bool)) (and x (let ((a x) (x false)) (exists ((x Bool)) (and a x)))))",
        "(let ((x true)) (exists ((y Bool)) (= y x)))",
        "(or false (exists ((x Bool)) (! x :named p)))",
        "(ite true (exists ((x Bool)) x) false)",
    ] {
        let out = run(
            &format!("(set-logic BVFP)(assert {assertion})(check-sat)"),
            &[],
        );
        assert_eq!(out.stdout, b"sat\n", "{assertion}: {out:?}");
    }
    for assertion in [
        "(forall ((x Bool)) (or x (not x)))",
        "(not (exists ((x Bool)) false))",
        "(= true (exists ((x Bool)) x))",
        "(ite (exists ((x Bool)) x) true false)",
        "(let ((p (exists ((x Bool)) x))) p)",
        "(exists ((x Bool)) (forall ((y Bool)) (or y (not y))))",
        "(exists ((x Bool) (x Bool)) x)",
        "(exists () true)",
        "(exists ((x Bool)))",
        "(exists ((x Bool Bool)) x)",
        "(exists ((x Bool)) false)",
        "(and (exists ((x Bool)) x) false)",
    ] {
        let out = run(
            &format!("(set-logic BVFP)(assert {assertion})(check-sat)"),
            &[],
        );
        assert_eq!(out.stdout, b"unknown\n", "{assertion}: {out:?}");
    }
    let deep = format!(
        "{}(exists ((x Bool)) x){}",
        "(and true ".repeat(513),
        ")".repeat(513)
    );
    let out = run(&format!("(set-logic BVFP)(assert {deep})(check-sat)"), &[]);
    assert_eq!(out.stdout, b"unknown\n", "{out:?}");
}

#[test]
fn ground_combined_fp_logics_reuse_the_original_judge() {
    for logic in ["QF_ABVFPLRA", "QF_UFFPDTNIRA", "QF_UFFP", "QF_AUFBVFP"] {
        let out = run(&format!("(set-logic {logic})(define-sort F () (_ FloatingPoint 3 3))(declare-const a (Array (_ BitVec 1) (_ BitVec 6)))(declare-const x F)(assert (= (select a #b0) #b001100))(assert (= x ((_ to_fp 3 3) (select a #b0))))(assert (fp.isNormal x))(check-sat)(push 1)(assert (fp.isZero x))(check-sat)(pop 1)(check-sat)"), &[]);
        assert_eq!(out.stdout, b"sat\nunsat\nsat\n", "{logic}: {out:?}");
    }
}

#[test]
fn fp_real_route_exact_models_values_definitions_and_scopes() {
    for logic in ["QF_FPLRA", "QF_BVFPLRA"] {
        let out = run(&format!("(set-option :produce-models true)(set-logic {logic})(define-sort R () Real)(define-fun reciprocal ((u R)) R (/ 1 u))(declare-const unused R)(define-fun half ((x R)) R (/ x 2))(declare-const x R)(declare-const f Float32)(assert (= x (- 1.5)))(assert (= f ((_ to_fp 8 24) RNE (half x))))(assert (< x 0 1))(assert (<= x x))(assert (> 1 0 x))(assert (>= x x))(assert (= (+ x 2 0.5) 1))(assert (= (- 2 0.5 1) 0.5))(assert (= (* x (- 2)) 3))(assert (distinct x 0))(assert (= (ite true x 0) x))(assert (= (ite false 0 x) x))(check-sat)(get-model)(get-value (x (fp.to_real f) (/ 2 3)))(push 1)(assert (> x 0))(check-sat)(pop 1)(check-sat)"), &[]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        assert!(text.starts_with("sat\n"), "{text}");
        assert!(
            text.contains("(define-fun |x| () Real (- (/ 3.0 2.0)))"),
            "{text}"
        );
        assert!(text.contains("((fp.to_real f) (- (/ 3.0 4.0)))"), "{text}");
        assert!(text.contains("((/ 2 3) (/ 2.0 3.0))"), "{text}");
        assert!(text.ends_with("unknown\nsat\n"), "{text}");
    }
}

#[test]
fn fp_real_route_symbolic_modes_and_exceptional_refusals() {
    for (mode, bits) in [
        ("RNE", 12),
        ("RNA", 13),
        ("RTP", 13),
        ("RTN", 12),
        ("RTZ", 12),
    ] {
        let out = run(&format!("(set-logic QF_FPLRA)(declare-const r RoundingMode)(declare-const x Real)(declare-const f (_ FloatingPoint 3 3))(assert (= r {mode}))(assert (= x (/ 9 8)))(assert (= f ((_ to_fp 3 3) r x)))(assert (= f ((_ to_fp 3 3) (_ bv{bits} 6))))(check-sat)"), &[]);
        assert_eq!(out.stdout, b"sat\n", "{out:?}");
    }
    for value in ["(_ NaN 8 24)", "(_ +oo 8 24)", "(_ -oo 8 24)"] {
        let out = run(
            &format!("(set-logic QF_FPLRA)(assert (= (fp.to_real {value}) 0))(check-sat)"),
            &[],
        );
        assert_eq!(out.stdout, b"unknown\n", "{out:?}");
    }
    let out = run("(set-option :print-success false)(set-logic QF_BVFPLRA)(assert (= ((_ to_fp 8 24) RTP (/ 1 3)) ((_ to_fp 8 24) #x3eaaaaab)))(check-sat)(exit)",&["--competition=single-query"]);
    assert_eq!(out.stdout, b"sat\n", "{out:?}");
}

#[test]
fn fp_array_definitions_keep_validation_variables_distinct_across_sorts() {
    let script = "(set-logic QF_ABVFP)(define-fun f ((m (Array (_ BitVec 1) (_ BitVec 8)))) (_ BitVec 8) (select m #b0))(define-fun g ((m (Array (_ BitVec 2) (_ BitVec 8)))) (_ BitVec 8) (select m #b00))(define-fun unused ((m (Array (_ BitVec 3) (_ BitVec 8)))) (_ BitVec 8) (select m #b000))(declare-fun a () (Array (_ BitVec 1) (_ BitVec 8)))(declare-fun b () (Array (_ BitVec 2) (_ BitVec 8)))(assert (= (f a) (g b)))(check-sat)";
    let out = run(script, &[]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n");
}

#[test]
fn fp_array_route_models_values_and_scopes() {
    let body = "(set-logic QF_ABVFP)(declare-fun a () (Array (_ BitVec 4) (_ BitVec 32)))(declare-fun x () (_ FloatingPoint 8 24))(assert (= (select a #x1) #x3f800000))(assert (= x ((_ to_fp 8 24) (select a #x1))))(assert (= (select (store a #x2 #x40000000) #x2) #x40000000))";
    let out = run(&format!("(set-option :produce-models true){body}(check-sat)(get-model)(get-value ((select a #x1) (select (store a #x1 #x40000000) #x1) (= a (store a #x1 #x3f800000))))(push 1)(assert (fp.isZero x))(check-sat)(pop 1)(check-sat)"), &[]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(
        text.contains("(define-fun |a| () (Array (_ BitVec 4) (_ BitVec 32))"),
        "{text}"
    );
    assert!(
        text.contains("((as const (Array (_ BitVec 4) (_ BitVec 32)))"),
        "{text}"
    );
    assert!(
        text.contains("((select a #x1) (_ bv1065353216 32))"),
        "{text}"
    );
    assert!(
        text.contains("((select (store a #x1 #x40000000) #x1) (_ bv1073741824 32))"),
        "{text}"
    );
    assert!(
        text.contains("((= a (store a #x1 #x3f800000)) true)"),
        "{text}"
    );
    assert!(text.ends_with("unsat\nsat\n"), "{text}");
    let out = run(
        &format!("(set-option :print-success false){body}(check-sat)(exit)"),
        &["--competition=single-query"],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n");
}

#[test]
fn fp_array_route_global_aliases_resets_and_refusals() {
    let out = run("(set-option :global-declarations true)(set-logic QF_ABVFP)(push 1)(define-sort A () (Array (_ BitVec 2) (_ BitVec 8)))(declare-const a A)(pop 1)(assert (= (select a #b00) #x01))(check-sat)(reset-assertions)(assert (= (select a #b00) #x02))(check-sat)(reset)(set-logic QF_ABVFP)(declare-const a (Array (_ BitVec 2) (_ BitVec 8)))(assert (= (select a #b00) #x03))(check-sat)", &[]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\nsat\nsat\n");
    for sort in [
        "(Array (_ BitVec 4) Float32)",
        "(Array (_ BitVec 4) Bool)",
        "(Array (_ BitVec 4) (Array (_ BitVec 4) Float32))",
    ] {
        let out = run(
            &format!("(set-logic QF_ABVFP)(declare-const a {sort})(check-sat)"),
            &[],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"sat\n");
    }
    for sort in [
        "(Array Bool (_ BitVec 8))",
        "(Array Float32 (_ BitVec 8))",
        "(Array (_ BitVec 4) (Array (_ BitVec 4) (Array (_ BitVec 4) Bool)))",
    ] {
        let out = run(
            &format!("(set-logic QF_ABVFP)(declare-const a {sort})(check-sat)"),
            &[],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"unknown\n");
    }
}

#[test]
fn bit_vector_array_scripts_hand_nested_arrays_to_the_fp_route() {
    let nested = "(Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8)))";
    // The native prefix keeps scopes and declarations made before the first nested array.
    let prefix = "(set-logic QF_ABV)(declare-fun a () (_ BitVec 4))(assert (bvugt a #x2))";
    let body = format!("(declare-fun m () {nested})(declare-fun n () {nested})(assert (= n (store m a (store (select m a) #x1 #x07))))(assert (= (select (select n a) #x1) (select (select m #x5) #x1)))(assert (not (= a #x5)))");
    let script = format!("(set-option :produce-models true){prefix}(push 1)(assert (= a #x0))(pop 1){body}(check-sat)(get-value (a (select (select m #x5) #x1)))");
    let out = run(&script, &[]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(
        text.contains("((select (select m #x5) #x1) (_ bv7 8))"),
        "{text}"
    );
    assert!(!text.contains("(a (_ bv0 4))"), "{text}");
    let out = run(
        &format!("{prefix}{body}(check-sat)"),
        &["--competition=single-query"],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n");
    // A nested array script with no model the route can judge stays unknown.
    let out = run(
        &format!("(set-logic QF_ABV)(declare-fun m () {nested})(assert (= (select m #x1) (select m #x2)))(check-sat)"),
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"unknown\n");
    // Scripts without nested arrays keep the native answers, refutations included.
    let out = run(
        "(set-logic QF_ABV)(declare-fun b () (Array (_ BitVec 4) (_ BitVec 8)))(assert (not (= (select (store b #x1 #x02) #x1) #x02)))(check-sat)",
        &[],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"unsat\n");
}

#[test]
fn quantified_nested_arrays_restore_rows_and_hide_witnesses() {
    let nested = "(Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8)))";
    let out = run(
        &format!(
            "(set-option :produce-models true)
            (set-logic ABVFP)
            (declare-const m {nested})
            (assert (exists ((i (_ BitVec 4)))
              (and (= i #x5) (= (select (select m i) #x1) #x07)
                   (fp.isSubnormal ((_ to_fp 3 5) (select (select m i) #x1))))))
            (check-sat)(get-model)(get-value ((select (select m #x5) #x1)))
            (push 1)(assert false)(check-sat)(pop 1)(check-sat)"
        ),
        &[],
    );
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("sat\n"), "{text}");
    assert_eq!(text.matches("define-fun").count(), 1, "{text}");
    assert!(
        text.contains(&format!("(define-fun |m| () {nested}")),
        "{text}"
    );
    assert!(
        text.contains("((select (select m #x5) #x1) (_ bv7 8))"),
        "{text}"
    );
    assert!(text.ends_with("unsat\nsat\n"), "{text}");
}

#[test]
fn fp_nested_array_route_models_updated_rows_and_refuses_other_shapes() {
    let nested = "(Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8)))";
    let declarations = format!("(set-logic QF_ABVFP)(declare-fun m () {nested})(declare-fun n () {nested})(declare-fun a () (_ BitVec 4))(declare-fun x () Float32)");
    let body = format!("{declarations}(assert (= n (store m a (store (select m a) #x1 #x07))))(assert (= (select (select n a) #x1) (select (select m #x5) #x1)))(assert (not (= a #x5)))(assert (= x ((_ to_fp 8 24) RNE (select (select m #x5) #x1))))");
    let out = run(
        &format!("(set-option :produce-models true){body}(check-sat)(get-model)(get-value ((select (select m #x5) #x1) (select n a)))"),
        &[],
    );
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(
        text.contains(&format!("(define-fun |m| () {nested}")),
        "{text}"
    );
    assert!(
        text.contains("((as const (Array (_ BitVec 4) (_ BitVec 8))) (_ bv0 8))"),
        "{text}"
    );
    assert!(
        text.contains("((select (select m #x5) #x1) (_ bv7 8))"),
        "{text}"
    );
    let out = run(
        &format!("(set-option :print-success false){body}(check-sat)(exit)"),
        &["--competition=single-query"],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n");
    for assertions in [
        // A let-bound row, updated under a condition and written back.
        "(assert (= a #x2))(assert (= n (let ((r (select m a))) (store m a (ite (= a #x2) (store r #x1 #x07) r)))))(assert (= (select (select n #x2) #x1) #x07))(assert (distinct m n))",
        // An inner let rebinding the row's index name leaves the row where it was selected.
        "(assert (= a #x1))(assert (let ((r (select m a))) (let ((a #x9)) (and (= (select r #x0) #x05) (= (select (select m a) #x0) #x06)))))",
    ] {
        let out = run(
            &format!("{declarations}{assertions}(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"sat\n", "{assertions}");
    }
    // Flattening preserves satisfiability, so checked refutations of the flattened script stand.
    for assertions in [
        "(assert (= (select (select m a) #x3) #x41))(assert (= (select (select (store m a (store (select m a) #x3 #x55)) a) #x3) #x41))",
        "(assert (= n (store m a (store (select m a) #x1 #x07))))(assert (= m n))(assert (= (select (select m a) #x1) #x08))",
    ] {
        let out = run(
            &format!("{declarations}(assert (fp.isNaN x)){assertions}(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"unsat\n", "{assertions}");
    }
    for assertion in [
        // A row of another array is not a point update of this one.
        "(assert (= n (store m a (select n #x1))))",
        // Equality of two rows compares whole inner arrays.
        "(assert (= (select m #x1) (select m #x2)))",
        // Rows from different selects share no flattened index.
        "(assert (= #x01 (select (ite (= a #x0) (select m #x1) (select m #x2)) #x3)))",
    ] {
        let out = run(&format!("{declarations}{assertion}(check-sat)"), &[]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"unknown\n", "{assertion}");
    }
}

#[test]
fn fp_nested_array_route_reads_rows_through_let_chains() {
    // Each let binds the row the previous one returns. Reading a row's index under a copy of
    // every binding doubled the flattened script at each let.
    let mut row = "(select m a)".to_owned();
    for k in 0..30 {
        row = format!("(let ((r (store {row} #x1 #x{k:02x}))) r)");
    }
    let declarations = "(set-logic QF_ABVFP)(declare-fun m () (Array (_ BitVec 4) (Array (_ BitVec 4) (_ BitVec 8))))(declare-fun a () (_ BitVec 4))(declare-fun x () Float32)";
    for (assertions, answer) in [
        (
            format!("(assert (= (select {row} #x1) #x1d))"),
            &b"sat\n"[..],
        ),
        (
            format!("(assert (fp.isNaN x))(assert (= (select {row} #x1) #x00))"),
            &b"unsat\n"[..],
        ),
    ] {
        let out = run(
            &format!("{declarations}{assertions}(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, answer);
    }
}

#[test]
fn fp_route_unary_modes_models_and_checked_unsat() {
    for (mode, sqrt, integral) in [
        ("RNE", "3fb504f3", "40000000"),
        ("RNA", "3fb504f3", "40400000"),
        ("RTP", "3fb504f4", "40400000"),
        ("RTN", "3fb504f3", "40000000"),
        ("RTZ", "3fb504f3", "40000000"),
    ] {
        let script = format!("(set-option :produce-models true)(set-logic QF_FP)(declare-const r RoundingMode)(declare-const x Float32)(declare-const y Float32)(assert (= r {mode}))(assert (= x (fp.sqrt r ((_ to_fp 8 24) #x40000000))))(assert (= y (fp.roundToIntegral r ((_ to_fp 8 24) #x40200000))))(assert (= x ((_ to_fp 8 24) #x{sqrt})))(assert (= y ((_ to_fp 8 24) #x{integral})))(check-sat)(get-model)(get-value ((fp.sqrt r (_ -zero 8 24)) (fp.roundToIntegral r (_ -zero 8 24))))(push 1)(assert (fp.isNegative x))(check-sat)");
        let out = run(&script, &[]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        assert!(text.starts_with("sat\n"), "{text}");
        assert!(text.contains("define-fun |x|"), "{text}");
        assert_eq!(
            text.matches("(fp #b1 #b00000000 #b00000000000000000000000)")
                .count(),
            2,
            "{text}"
        );
        assert!(text.ends_with("unsat\n"), "{text}");
    }
}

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
fn fp_route_scopes_models_and_checked_unsat() {
    let script = "(set-option :produce-models true)(set-logic QF_FP)(declare-const x Float32)(assert (= x (_ +zero 8 24)))(check-sat)(get-model)(push 1)(assert (not (fp.isZero x)))(check-sat)(pop 1)(check-sat)(get-model)";
    let out = run(script, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.lines().filter(|s| *s == "sat").count(), 2, "{text}");
    assert_eq!(text.lines().filter(|s| *s == "unsat").count(), 1, "{text}");
    assert!(!text.lines().any(|s| s == "unknown"), "{text}");
    assert!(text.contains("define-fun |x| () (_ FloatingPoint 8 24) (fp #b0 #b00000000 #b00000000000000000000000)"), "{text}");
}

#[test]
fn fp_route_models_rounding_values_and_ground_fp_logic() {
    for logic in ["QF_FP", "QF_BVFP", "FP"] {
        let script = format!("(set-option :produce-models true)(set-logic {logic})(define-sort F () (_ FloatingPoint 3 3))(declare-const x F)(declare-const r RoundingMode)(assert (= r RNA))(assert (= x (fp.add r (fp #b0 #b011 #b00) (fp #b0 #b000 #b10))))(check-sat)(get-model)(get-value (x r (fp.isNormal x)))");
        let out = run(&script, &[]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        assert!(text.starts_with("sat\n"), "{text}");
        assert!(text.contains("(fp #b0 #b011 #b01)"), "{text}");
        assert!(text.contains("RoundingMode RNA"), "{text}");
        assert!(text.contains("((fp.isNormal x) true)"), "{text}");
    }
}

#[test]
fn fp_route_refusals_stay_unknown_and_retire_models() {
    for (term, expected) in [
        ("(fp.sqrt #b000 x)", "unknown\n"),
        ("((_ to_fp 8 24) RNE 1.0)", "sat\n"),
    ] {
        let out = run(
            &format!("(set-option :print-success false)(set-logic QF_FP)(declare-fun x () Float32)(assert (= x {term}))(check-sat)"),
            &["--competition=single-query"],
        );
        assert!(out.status.success());
        assert_eq!(out.stdout, expected.as_bytes());
        assert!(out.stderr.is_empty());
    }
    let out = run(
        "(set-logic FP)(assert (forall ((x Float32)) (fp.eq x x)))(check-sat)",
        &[],
    );
    assert_eq!(out.stdout, b"unsat\n");
    let out = run(
        "(set-option :produce-models true)(set-logic QF_FP)(check-sat)(push 1)(get-model)",
        &[],
    );
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains("no current sat model"));
}

#[test]
fn fp_route_reset_assertions_and_global_declarations() {
    let out = run("(set-option :global-declarations true)(set-logic QF_FP)(push 1)(declare-const x Float32)(pop 1)(assert (fp.isZero x))(check-sat)(reset-assertions)(assert (fp.isNaN x))(check-sat)(reset)(set-logic QF_BVFP)(assert (fp.eq (_ -zero 8 24) (_ +zero 8 24)))(check-sat)", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert_eq!(out.stdout, b"sat\nsat\nsat\n");
}

#[test]
fn fp_get_value_bad_width_is_refused_without_losing_the_model() {
    let out = run("(set-option :produce-models true)(set-logic QF_FP)(check-sat)(get-value (((_ rotate_left 1) (_ bv0 0))))(get-model)", &[]);
    assert_ne!(out.status.code(), Some(101));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.starts_with("sat\n"), "{text}");
    assert!(text.contains("unsupported original BV width"), "{text}");
    assert!(text.ends_with("(\n)\n"), "{text}");
}

#[test]
fn fp_route_classifies_orders_and_selects_defined_extrema() {
    let script = "(set-option :produce-models true)(set-logic QF_FP)(define-fun one () Float32 ((_ to_fp 8 24) #x3f800000))(define-fun two () Float32 ((_ to_fp 8 24) #x40000000))(define-fun minus-one () Float32 ((_ to_fp 8 24) #xbf800000))(assert (and (= (fp.min one two) one) (= (fp.min two one) one) (= (fp.max one two) two) (= (fp.max two one) two) (= (fp.min (_ NaN 8 24) one) one) (= (fp.max one (_ NaN 8 24)) one) (= (fp.abs minus-one) one) (= (fp.neg one) minus-one) (fp.lt minus-one one) (fp.gt two one) (fp.leq (_ -zero 8 24) (_ +zero 8 24)) (fp.geq one one) (fp.isNormal one) (fp.isSubnormal ((_ to_fp 8 24) #x00000001)) (fp.isInfinite (_ +oo 8 24)) (fp.isPositive (_ +oo 8 24)) (fp.isNegative (_ -oo 8 24)) (fp.isZero (_ -zero 8 24))))(check-sat)(get-model)";
    let out = run(script, &[]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n(\n)\n");
}

#[test]
fn fp_route_refuses_malformed_tokens_and_preserves_quoted_identifiers() {
    for body in [
        r#"(assert "true")"#,
        r#"(declare-const x (_ FloatingPoint "8" 24))"#,
        "(declare-const x (_ FloatingPoint |8| 24))",
        "(declare-const x (|_| FloatingPoint 8 24))",
        "(assert (= |#b1| #b1))",
        r##"(assert (= "#b1" #b1))"##,
        r#"(assert ("fp.eq" (_ +zero 8 24) (_ +zero 8 24)))"#,
    ] {
        let out = run(
            &format!("(set-logic QF_FP){body}(check-sat)"),
            &["--competition"],
        );
        assert!(out.status.success(), "{body}: {out:?}");
        assert_eq!(out.stdout, b"unknown\n", "{body}");
    }
    let out = run("(set-logic QF_FP)(declare-const |#b1| Bool)(define-fun |let| ((p Bool)) Bool p)(assert (|let| |#b1|))(assert (= (concat #b1 #b0) #b10))(check-sat)", &[]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"sat\n");
    let out = run(
        r#"(set-option :produce-models true)(set-logic QF_FP)(check-sat)(get-value ("true"))(get-model)"#,
        &[],
    );
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("unsupported original atom"), "{text}");
    assert!(text.ends_with("(\n)\n"), "{text}");
}
