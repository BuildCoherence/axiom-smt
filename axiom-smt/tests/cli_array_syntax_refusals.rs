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
        assert_eq!(error.kind(), ErrorKind::BrokenPipe);
    }
    child.wait_with_output().unwrap()
}

fn refuses(script: &str) {
    let output = transcript(script, &["--competition"]);
    assert!(!output.status.success(), "{script}: {output:?}");
    assert_eq!(output.stdout, b"(error \"command failed\")\n", "{script}");
    assert!(output.stderr.is_empty(), "{script}: {output:?}");
}

const SORT: &str = "(declare-sort I 0)(declare-sort E 0)
    (declare-fun a () (Array I E))(check-sat)";
const SELECT: &str = "(declare-sort A 0)(declare-sort I 0)(declare-sort E 0)
    (declare-const a A)(declare-const i I)(declare-const e E)
    (assert (= (select a i) e))(check-sat)";
const STORE: &str = "(declare-sort A 0)(declare-sort I 0)(declare-sort E 0)
    (declare-const a A)(declare-const i I)(declare-const e E)
    (assert (= (store a i e) a))(check-sat)";

#[test]
fn array_sort_without_set_logic_refuses_before_any_status() {
    refuses(SORT);
}

#[test]
fn array_sort_under_qf_uf_refuses_before_any_status() {
    refuses(&format!("(set-logic QF_UF){SORT}"));
}

#[test]
fn select_without_set_logic_refuses_before_any_status() {
    refuses(SELECT);
}

#[test]
fn select_under_qf_uf_refuses_before_any_status() {
    refuses(&format!("(set-logic QF_UF){SELECT}"));
}

#[test]
fn store_without_set_logic_refuses_before_any_status() {
    refuses(STORE);
}

#[test]
fn store_under_qf_uf_refuses_before_any_status() {
    refuses(&format!("(set-logic QF_UF){STORE}"));
}

#[test]
fn plain_array_rejection_preserves_the_stack_and_releases_the_rejected_name() {
    for prefix in ["", "(set-logic QF_UF)"] {
        let script = format!(
            "{prefix}(declare-sort I 0)(declare-sort E 0)
             (declare-const p Bool)(assert p)
             (declare-fun a () (Array I E))
             (declare-const a Bool)(assert a)(check-sat)
             (assert (not p))(check-sat)"
        );
        let output = transcript(&script, &[]);
        assert!(!output.status.success(), "{script}: {output:?}");
        assert!(output.stderr.is_empty(), "{script}: {output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        let lines: Vec<_> = stdout.lines().collect();
        assert_eq!(lines.len(), 3, "{script}: {stdout}");
        assert!(lines[0].starts_with("(error \""), "{script}: {stdout}");
        assert!(lines[0].contains("Malformed"), "{script}: {stdout}");
        assert_eq!(&lines[1..], &["sat", "unsat"], "{script}: {stdout}");
    }
}
