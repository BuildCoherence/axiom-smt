use std::io::Write;
use std::process::{Command, Stdio};

fn run(body: &str, expected: &str) {
    let mut child = Command::new("timeout")
        .args([
            "-s",
            "9",
            "30",
            env!("CARGO_BIN_EXE_axiom-smt"),
            "--competition",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    write!(
        child.stdin.take().unwrap(),
        "(set-option :produce-models true)(set-logic QF_BVLRA){body}"
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
}

#[test]
fn exact_rational_models_follow_shared_boolean_guards() {
    run(
        "(declare-const r Real)(declare-const x (_ BitVec 4))(declare-const p Bool)
        (assert (= p (= x #b1010)))(assert p)
        (assert (= r (ite p (/ 1 3) (/ 2 7))))
        (check-sat)(get-value (r x p))
        (push 1)(assert (> r 1))(check-sat)(pop 1)(check-sat)
        (get-value ((+ r (/ 2 3))))",
        "sat\n((r (/ 1.0 3.0)) (x #b1010) (p true))\nunsat\nsat\n(((+ r (/ 2 3)) 1.0))\n",
    );
}

#[test]
fn rational_word_circuits_preserve_wraparound_and_width_changes() {
    run(
        "(declare-const r Real)(assert (= r 0.125))
        (declare-const x (_ BitVec 4))(assert (= x #b1111))
        (assert (= (bvadd x #b0001) #b0000))
        (assert (= (bvsub #b0000 x) #b0001))
        (assert (= (bvneg x) #b0001))
        (assert (= ((_ sign_extend 4) x) #xff))
        (assert (= ((_ zero_extend 4) x) #x0f))
        (assert (= ((_ extract 5 2) (concat x #b0011)) #b1100))
        (assert (bvslt x #b0000))(assert (bvugt x #b0000))
        (check-sat)(get-value (r x))",
        "sat\n((r (/ 1.0 8.0)) (x #b1111))\n",
    );
}

#[test]
fn rational_word_operators_use_the_original_semantics() {
    for (term, value) in [
        ("(bvnot x)", "#b0101"),
        ("(bvand x #b1100)", "#b1000"),
        ("(bvor x #b1100)", "#b1110"),
        ("(bvxor x #b1100)", "#b0110"),
        ("(bvnand x #b1100)", "#b0111"),
        ("(bvnor x #b1100)", "#b0001"),
        ("(bvxnor x #b1100)", "#b1001"),
        ("(bvcomp x x)", "#b1"),
        ("(bvmul x #b0011)", "#b1110"),
        ("(bvshl x #b0001)", "#b0100"),
        ("(bvlshr x #b0001)", "#b0101"),
        ("(bvashr x #b0001)", "#b1101"),
        ("(bvudiv x #b0011)", "#b0011"),
        ("(bvurem x #b0011)", "#b0001"),
        ("(bvsdiv x #b0011)", "#b1110"),
        ("(bvsrem x #b0011)", "#b0000"),
        ("(bvsmod x #b0011)", "#b0000"),
        ("((_ repeat 2) ((_ extract 1 0) x))", "#b1010"),
        ("((_ rotate_left 1) x)", "#b0101"),
        ("((_ rotate_right 1) x)", "#b0101"),
        ("(bvadd #b1111 #b0001)", "#b0000"),
    ] {
        run(
            &format!(
                "(declare-const r Real)(assert (= r (/ 2 7)))
                (declare-const x (_ BitVec 4))(assert (= x #b1010))
                (assert (= {term} {value}))(check-sat)"
            ),
            "sat\n",
        );
    }
}

#[test]
fn real_function_tables_and_generated_bit_names_keep_their_domains() {
    run(
        "(declare-const __bv_bit_0 Bool)(assert __bv_bit_0)
        (declare-const r Real)(assert (= r (/ 5 9)))
        (declare-fun f (Real) (_ BitVec 1))
        (declare-fun g ((_ BitVec 1)) Real)
        (assert (= (f r) #b1))(assert (= (g #b1) r))
        (check-sat)(get-value ((f r) (g #b1) __bv_bit_0))",
        "sat\n(((f r) #b1) ((g #b1) (/ 5.0 9.0)) (__bv_bit_0 true))\n",
    );
}

#[test]
fn rational_aliases_scopes_and_resets_keep_live_assertions() {
    run(
        "(define-sort R () Real)(declare-const r R)(assert (= r (/ 1 7)))
        (define-fun id ((v Real)) Real v)
        (push 1)(declare-const x (_ BitVec 1))(assert (= x #b1))
        (assert (= (id r) (/ 1 7)))(check-sat)(pop 1)
        (check-sat)(reset-assertions)(check-sat)
        (reset)(set-logic QF_BVLRA)(assert false)(check-sat)",
        "sat\nsat\nsat\nunsat\n",
    );
}

#[test]
fn checked_native_or_mixed_replay_is_required_for_published_refutations() {
    run(
        "(push 1)(declare-const x (_ BitVec 2))
        (assert (= x #b00))(assert (= x #b01))(check-sat)(pop 1)
        (declare-const r Real)(assert (= r 0))
        (declare-const x (_ BitVec 1))
        (assert (or (= x #b0) (> r 0)))
        (assert (or (= x #b1) (< r 0)))(check-sat)
        (reset-assertions)(check-sat)",
        "unsat\nunsat\nsat\n",
    );
}

#[test]
fn boolean_word_equalities_restore_high_bits_and_conditional_words() {
    run(
        "(declare-const r Real)(assert (= r (/ 1 3)))
        (declare-const __bv_bit_0 Bool)(assert (not __bv_bit_0))
        (declare-const x (_ BitVec 16))(declare-const y (_ BitVec 16))
        (declare-const unused (_ BitVec 16))
        (assert (= x #x8001 (ite (> r 0) #x8001 #x0000)))
        (assert (= y (_ bv65538 16)))
        (assert (distinct x y #x8002))
        (assert (= (ite __bv_bit_0 y x) x))
        (check-sat)(get-value (x y r __bv_bit_0 (= unused unused)))
        (push 1)(assert (distinct x y x))(check-sat)(pop 1)
        (check-sat)",
        "sat\n((x #b1000000000000001) (y #b0000000000000010) (r (/ 1.0 3.0)) (__bv_bit_0 false) ((= unused unused) true))\nunsat\nsat\n",
    );
}

#[test]
fn boolean_word_equalities_preserve_negated_and_nary_comparisons() {
    run(
        "(declare-const r Real)(assert (= r (/ 2 7)))
        (declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))
        (declare-const z (_ BitVec 2))
        (assert (not (= x y z)))(assert (not (distinct x y z)))
        (assert (= x #b01))(assert (= y #b10))(assert (= z #b01))
        (assert (= (ite (< r 0) y x) #b01))
        (check-sat)(get-value (x y z))",
        "sat\n((x #b01) (y #b10) (z #b01))\n",
    );
}
