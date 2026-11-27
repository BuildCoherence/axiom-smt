use std::io::Write;
use std::process::{Command, Stdio};

fn run(source: &str) -> String {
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
    write!(child.stdin.take().unwrap(), "{source}").unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.stderr.is_empty(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn word_fragment_preserves_high_bits_literals_and_scope() {
    for (source, expected) in [
        (
            include_str!("fixtures/mixed_admission/top_bit.smt2"),
            "sat\n",
        ),
        (
            include_str!("fixtures/mixed_admission/ite_order.smt2"),
            "sat\n",
        ),
        (
            include_str!("fixtures/mixed_admission/nary_scope.smt2"),
            "unsat\nsat\n",
        ),
        (
            include_str!("fixtures/mixed_admission/literal.smt2"),
            "sat\n",
        ),
        (
            include_str!("fixtures/mixed_admission/literal_modulus.smt2"),
            "sat\n",
        ),
        (
            include_str!("fixtures/mixed_admission/scoped_consumer.smt2"),
            "sat\nsat\n",
        ),
    ] {
        assert_eq!(run(source), expected, "{source}");
    }
}

#[test]
fn shadowing_scopes_and_unsupported_fragments_never_create_refutations() {
    for source in [
        include_str!("fixtures/mixed_admission/let_shadow.smt2"),
        include_str!("fixtures/mixed_admission/parameter_shadow.smt2"),
        include_str!("fixtures/mixed_admission/popped_definition.smt2"),
        include_str!("fixtures/mixed_admission/simultaneous_let.smt2"),
        include_str!("fixtures/mixed_admission/popped_named_false.smt2"),
        include_str!("fixtures/mixed_admission/negative_conversion.smt2"),
        include_str!("fixtures/mixed_admission/equal_uf_arguments.smt2"),
        include_str!("fixtures/mixed_admission/named_parameter.smt2"),
        include_str!("fixtures/mixed_admission/duplicate_definition.smt2"),
        "(set-option :global-declarations true)(set-logic QF_UFBVLIA)
        (declare-fun s (Int) (_ BitVec 8))(define-fun saved () Bool false)
        (push 1)(assert saved)(pop 1)(assert (or true saved))(check-sat)",
        "(set-logic QF_BVLRA)(declare-const r Real)(assert (> r 0))
        (declare-const |__bv_bit_0| Bool)(declare-const x (_ BitVec 16))
        (assert (= x #x8000))(check-sat)",
    ] {
        assert!(!run(source).lines().any(|line| line == "unsat"), "{source}");
    }
}

#[test]
fn false_terminal_binds_only_live_assertions_and_full_valid_reads() {
    assert_eq!(
        run("(set-logic QF_UFBVLIA)(declare-fun s (Int) (_ BitVec 8))
        (define-fun saved () Bool false)(push 1)(assert saved)(check-sat)
        (pop 1)(assert (= (s 0) #x01))(check-sat)
        (reset-assertions)(check-sat)(reset)(set-logic QF_BVLRA)
        (declare-const r Real)(assert (let ((f false)) f))(check-sat)"),
        "unsat\nsat\nsat\nunsat\n"
    );
    assert!(
        !run("(set-logic QF_BVLRA)(declare-const r Real)(assert false)
        (check-sat-assuming ())")
        .lines()
        .any(|line| line == "unsat")
    );
}
