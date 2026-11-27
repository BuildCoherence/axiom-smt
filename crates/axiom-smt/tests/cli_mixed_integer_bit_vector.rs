use std::io::Write;
use std::process::{Command, Stdio};

fn run(body: &str, expected: &str) {
    for logic in ["QF_UFBVLIA", "QF_AUFBVLIA", "QF_AUFBVNIA"] {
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
            "(set-option :produce-models true)(set-logic {logic}){body}"
        )
        .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{logic}: {output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            expected,
            "{logic}"
        );
    }
}

#[test]
fn integer_conversions_keep_unsigned_values_and_euclidean_remainders() {
    run(
        "(declare-const i Int)(declare-const x (_ BitVec 8))
        (assert (= i (- 257)))(assert (= x ((_ int2bv 8) i)))
        (assert (= (bv2nat x) 255))(assert (= (ubv_to_int x) 255))
        (assert (= ((_ nat2bv 8) (+ i 258)) #x01))
        (check-sat)(get-value (i x (bv2nat x) ((_ int2bv 8) 256)))",
        "sat\n((i (- 257)) (x #b11111111) ((bv2nat x) 255) (((_ int2bv 8) 256) #b00000000))\n",
    );
}

#[test]
fn unbounded_linear_integers_link_to_bit_vector_values() {
    run(
        "(declare-const i Int)(declare-const j Int)(declare-const x (_ BitVec 4))
        (assert (= (- j (* (- 3) i)) 1000000000000000000000000000000))
        (assert (= i 333333333333333333333333333333))
        (assert (= x ((_ int2bv 4) j)))(assert (= (bv2nat x) j))
        (check-sat)(get-value (j x))
        (push 1)(assert (= j 2))(check-sat)(pop 1)(check-sat)",
        "sat\n((j 1) (x #b0001))\nunknown\nsat\n",
    );
}

#[test]
fn mixed_models_preserve_function_argument_sorts_and_arrays() {
    run(
        "(declare-fun f (Int) (_ BitVec 4))
        (declare-const a (Array (_ BitVec 4) Int))
        (declare-const i Int)(assert (= i 3))
        (assert (= (f i) #b1010))
        (assert (= a (store a (f i) 42)))
        (assert (= (select a #b1010) (+ i 39)))
        (check-sat)(get-value ((f i) (select a #b1010) (bv2nat (f i))))",
        "sat\n(((f i) #b1010) ((select a #b1010) 42) ((bv2nat (f i)) 10))\n",
    );
}

#[test]
fn mixed_bit_operations_keep_overflow_signed_order_and_width_changes() {
    run(
        "(declare-const i Int)(declare-const x (_ BitVec 4))
        (assert (= i 15))(assert (= x ((_ int2bv 4) i)))
        (assert (= (bvadd x #b0001) #b0000))
        (assert (bvslt x #b0000))(assert (bvugt x #b0000))
        (assert (= (bvand x #b1010) #b1010))
        (assert (= ((_ sign_extend 4) x) #xff))
        (assert (= ((_ zero_extend 4) x) #x0f))
        (assert (= ((_ extract 3 0) (concat x #b0011)) #b0011))
        (check-sat)(get-value ((bvsub #b0000 x) (bvneg x) (bvxor x #b1010)))",
        "sat\n(((bvsub #b0000 x) #b0001) ((bvneg x) #b0001) ((bvxor x #b1010) #b0101))\n",
    );
}

#[test]
fn conversions_are_exact_beyond_machine_word_widths() {
    run(
        "(declare-const i Int)(declare-const x (_ BitVec 65))
        (assert (= i 18446744073709551616))
        (assert (= x ((_ int2bv 65) i)))(assert (= (bv2nat x) i))
        (check-sat)(get-value ((ubv_to_int x)))",
        "sat\n(((ubv_to_int x) 18446744073709551616))\n",
    );
}

#[test]
fn mixed_refutations_and_nonlinear_integer_terms_do_not_publish_unsat() {
    run(
        "(declare-const i Int)(declare-const j Int)(declare-const x (_ BitVec 2))
        (push 1)(assert (= (bv2nat x) 4))(check-sat)(pop 1)
        (push 1)(assert (= (* i j) 1))(check-sat)(pop 1)
        (assert (= i 2))(assert (= x ((_ nat2bv 2) i)))
        (check-sat)(get-value (i x))",
        "unknown\nunknown\nsat\n((i 2) (x #b10))\n",
    );
}

#[test]
fn constant_word_circuits_agree_with_printed_model_evaluation() {
    for (term, value) in [
        ("(bvnot #b1010)", 5),
        ("(bvand #b1010 #b1100)", 8),
        ("(bvor #b1010 #b1100)", 14),
        ("(bvxor #b1010 #b1100)", 6),
        ("(bvnand #b1010 #b1100)", 7),
        ("(bvnor #b1010 #b1100)", 1),
        ("(bvxnor #b1010 #b1100)", 9),
        ("(bvcomp #b1010 #b1010)", 1),
        ("(bvmul #b1010 #b0011)", 14),
        ("(bvshl #b1010 #b0001)", 4),
        ("(bvlshr #b1010 #b0001)", 5),
        ("(bvashr #b1010 #b0001)", 13),
        ("(bvudiv #b1010 #b0011)", 3),
        ("(bvurem #b1010 #b0011)", 1),
        ("(bvsdiv #b1010 #b0011)", 14),
        ("(bvsrem #b1010 #b0011)", 0),
        ("(bvsmod #b1010 #b0011)", 0),
        ("((_ repeat 2) #b10)", 10),
        ("((_ rotate_left 1) #b1010)", 5),
        ("((_ rotate_right 1) #b1010)", 5),
        ("(bvneg #b0011)", 13),
        ("(bvsub #b0010 #b0011)", 15),
        ("(bvadd #b1111 #b0001)", 0),
        ("(_ bv19 4)", 3),
    ] {
        run(
            &format!("(assert (= (bv2nat {term}) {value}))(check-sat)"),
            "sat\n",
        );
    }
    for term in [
        "(bvult #b0010 #b0011)",
        "(bvult #b0010 #b1111)",
        "(bvule #b0011 #b0011)",
        "(bvugt #b1010 #b0011)",
        "(bvuge #b1010 #b0011)",
        "(bvslt #b1010 #b0011)",
        "(bvsle #b1010 #b1010)",
        "(bvsgt #b0011 #b1010)",
        "(bvsge #b1010 #b1010)",
    ] {
        run(
            &format!("(declare-const i Int)(assert (= i 0))(assert {term})(check-sat)"),
            "sat\n",
        );
    }
}

#[test]
fn native_prefix_assumptions_and_mixed_macro_scopes_keep_their_models() {
    run(
        "(declare-const p Bool)(check-sat-assuming (p (not p)))
        (declare-const i Int)(declare-const x (_ BitVec 4))
        (define-fun f ((n Int)) (_ BitVec 4) ((_ int2bv 4) (- n)))
        (assert (= i 1))(assert (= x (let ((a i)) (f a))))
        (check-sat)(get-value (x))
        (push 1)(assert (= (ubv_to_int x) 0))(check-sat)(pop 1)(check-sat)",
        "unsat\nsat\n((x #b1111))\nunknown\nsat\n",
    );
}

#[test]
fn native_prefix_identifiers_do_not_select_integer_syntax() {
    run(
        "(declare-const Int Bool)(assert Int)
        (define-fun id ((Int (_ BitVec 1))) (_ BitVec 1) Int)
        (assert (= (id #b1) #b1))
        (assert (= (let ((Int #b1)) Int) #b1))
        (check-sat-assuming ((not Int)))(check-sat)(get-value (Int))",
        "unsat\nsat\n((Int true))\n",
    );
}

#[test]
fn malformed_mixed_value_queries_preserve_the_current_model() {
    for term in [
        "((_ int2bv) 1)",
        "((_ int2bv 0) 1)",
        "(not)",
        "(ite true 1)",
        "(bvand #b0)",
    ] {
        let mut child = Command::new("timeout")
            .args(["-s", "9", "30", env!("CARGO_BIN_EXE_axiom-smt")])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        write!(
            child.stdin.take().unwrap(),
            "(set-option :produce-models true)(set-logic QF_UFBVLIA)
            (declare-const i Int)(assert (= i 1))(check-sat)(get-value ({term}))(get-value (i))"
        )
        .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n(error "), "{text}");
        assert!(text.ends_with("((i 1))\n"), "{text}");
    }
}

#[test]
fn rejected_native_mutations_cannot_weaken_a_later_mixed_query() {
    let mut child = Command::new("timeout")
        .args(["-s", "9", "30", env!("CARGO_BIN_EXE_axiom-smt")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    write!(
        child.stdin.take().unwrap(),
        "(set-logic QF_UFBVLIA)
        (push 1 1)(assert false)(pop 1)(check-sat)
        (declare-const i Int)(check-sat)
        (reset)(set-option :produce-models true)(set-logic QF_UFBVLIA)
        (declare-const i Int)(assert (= i 1))(check-sat)(get-value (i))"
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let statuses: Vec<_> = text
        .lines()
        .filter(|s| matches!(*s, "sat" | "unsat" | "unknown"))
        .collect();
    assert_eq!(statuses, ["unsat", "unknown", "sat"], "{text}");
    assert!(text.ends_with("((i 1))\n"), "{text}");
}
