#![cfg(feature = "proofs")]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");
static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let index = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("axiom-cli-proof-{}-{index}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn run(source: &[u8], destination: &Path, extra: &[&str]) -> Output {
    let mut child = Command::new(BINARY)
        .arg("--proofs")
        .arg(format!("--proof-output={}", destination.display()))
        .args(extra)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn unsat_writes_graph_proof_before_status() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n");
    assert!(output.stderr.is_empty());
    let proof = fs::read_to_string(destination).unwrap();
    assert!(proof.contains("(assume a0 p)"));
    assert!(proof.contains("(assume a1 (not p))"));
    assert!(proof
        .lines()
        .last()
        .unwrap()
        .contains("(cl) :rule resolution"));
}

#[test]
fn named_assertions_and_quoted_symbols_are_exported() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(set-logic QF_UF)(declare-const |p space| Bool)(assert (! |p space| :named |hyp one|))(assert (! (not |p space|) :named hyp2))(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n");
    let proof = fs::read_to_string(destination).unwrap();
    assert!(proof.contains("(assume |hyp one| |p space|)"));
    assert!(proof.contains("(assume hyp2 (not |p space|))"));
}

#[test]
fn unused_named_assertions_cannot_capture_generated_proof_ids() {
    let cases = [
        (
            b"(declare-const p Bool)(declare-const q Bool)(assert p)(assert (! q :named a0))(assert (not p))(check-sat)".as_slice(),
            "(assume a0_1 p)",
            "(step s0 ",
        ),
        (
            b"(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert (! q :named a0))(assert (! r :named s0))(assert (not p))(check-sat)".as_slice(),
            "(assume a0_1 p)",
            "(step s1 ",
        ),
    ];
    for (source, assumption, first_step) in cases {
        let scratch = Scratch::new();
        let destination = scratch.path("proof.alethe");
        fs::write(&destination, []).unwrap();
        let output = run(source, &destination, &[]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"unsat\n");
        let proof = fs::read_to_string(destination).unwrap();
        assert!(proof.contains(assumption));
        assert!(proof.contains(first_step));
        assert!(!proof.contains("(assume a0 p)"));
        assert!(!proof.contains("(step s0 ") || first_step == "(step s0 ");
    }
}

#[test]
fn direct_unary_predicate_congruence_exports() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun p (U) Bool)(assert (= a b))(assert (p a))(assert (not (p b)))(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n");
    assert!(fs::read_to_string(destination)
        .unwrap()
        .contains(":rule eq_congruent_pred"));
}

#[test]
fn multi_edge_predicate_witness_is_unsupported_before_status() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun p (U) Bool)(assert (= a b))(assert (= b c))(assert (p a))(assert (not (p c)))(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("unsupported proof shape"));
    assert!(fs::read(destination).unwrap().is_empty());
}

#[test]
fn deep_not_derivation_exports_without_recursive_walk() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let depth = 199;
    let term = format!("{}p{}", "(not ".repeat(depth), ")".repeat(depth));
    let source =
        format!("(set-logic QF_UF)(declare-const p Bool)(assert p)(assert {term})(check-sat)");
    let output = run(source.as_bytes(), &destination, &[]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\n");
    let proof = fs::read_to_string(destination).unwrap();
    assert!(
        proof
            .lines()
            .filter(|line| line.starts_with("(step "))
            .count()
            > 300
    );
    assert!(proof
        .lines()
        .last()
        .unwrap()
        .contains("(cl) :rule resolution"));
}

#[test]
fn shared_equality_terms_keep_assertion_orientation() {
    for (assertions, rule) in [
        ("(assert (p a))(assert (= b a))(assert (not (p b)))", "symm"),
        ("(assert (= a b))(assert (not (= b a)))", "not_symm"),
    ] {
        let scratch = Scratch::new();
        let destination = scratch.path("proof.alethe");
        fs::write(&destination, []).unwrap();
        let source = format!("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun p (U) Bool){assertions}(check-sat)");
        let output = run(source.as_bytes(), &destination, &[]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"unsat\n");
        let proof = fs::read_to_string(destination).unwrap();
        assert!(proof.contains(&format!(":rule {rule} ")));
        if rule == "symm" {
            let congruence = proof
                .lines()
                .find(|line| line.contains(":rule eq_congruent_pred"))
                .unwrap();
            assert!(congruence.contains("(cl (not (= a b))"));
        }
        assert!(proof
            .lines()
            .any(|line| line.starts_with("(assume ") && line.contains("(= b a)")));
    }
}

#[test]
fn unsupported_shape_has_no_status_and_clears_proof() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(set-logic QF_UF)(declare-const p Bool)(assert (and p (not p)))(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("unsupported proof shape"));
    assert!(fs::read(destination).unwrap().is_empty());
}

#[test]
fn destination_must_be_empty_predeclared_regular_file() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    let source = b"(assert false)(check-sat)";

    let missing = run(source, &destination, &[]);
    assert!(!missing.status.success());
    assert!(missing.stdout.is_empty());
    assert!(!destination.exists());

    fs::write(&destination, b"sentinel").unwrap();
    let occupied = run(source, &destination, &[]);
    assert!(!occupied.status.success());
    assert!(occupied.stdout.is_empty());
    assert_eq!(fs::read(&destination).unwrap(), b"sentinel");

    #[cfg(unix)]
    {
        fs::remove_file(&destination).unwrap();
        let target = scratch.path("target");
        fs::write(&target, []).unwrap();
        std::os::unix::fs::symlink(&target, &destination).unwrap();
        let linked = run(source, &destination, &[]);
        assert!(!linked.status.success());
        assert!(linked.stdout.is_empty());
        assert!(fs::read(target).unwrap().is_empty());
    }
}

#[test]
fn proof_output_rejects_second_check_without_second_result() {
    let scratch = Scratch::new();
    let destination = scratch.path("proof.alethe");
    fs::write(&destination, []).unwrap();
    let source = b"(assert false)(check-sat)(reset)(check-sat)";
    let output = run(source, &destination, &[]);
    assert!(!output.status.success());
    assert!(output.stdout.starts_with(b"unsat\n"));
    assert!(String::from_utf8_lossy(&output.stdout)
        .contains("--proof-output accepts one check per process"));
    assert!(!fs::read(destination).unwrap().is_empty());
}

#[test]
fn proof_output_rejected_second_check_preserves_model_and_values() {
    for command in ["(check-sat)", "(check-sat-assuming (p))"] {
        let scratch = Scratch::new();
        let destination = scratch.path("proof.alethe");
        fs::write(&destination, []).unwrap();
        let prefix = "(set-option :produce-models true)(declare-const p Bool)(declare-sort U 0)(declare-const a U)(check-sat)";
        let requests = "(get-model)(get-value (p a))";
        let before = run(format!("{prefix}{requests}").as_bytes(), &destination, &[]);
        assert!(before.status.success(), "{before:?}");
        let after = run(
            format!("{prefix}{command}{requests}").as_bytes(),
            &destination,
            &[],
        );
        assert!(!after.status.success(), "{after:?}");
        let before = String::from_utf8(before.stdout).unwrap();
        let after = String::from_utf8(after.stdout).unwrap();
        let mut lines = after.lines();
        assert_eq!(lines.next(), Some("sat"));
        let error = lines.next().unwrap();
        assert!(error.starts_with("(error "));
        assert!(error.contains("--proof-output accepts one check per process"));
        assert_eq!(
            lines.collect::<Vec<_>>(),
            before.lines().skip(1).collect::<Vec<_>>()
        );
        assert!(fs::read(&destination).unwrap().is_empty());
    }
}
