use std::fs;
use std::io::Write;
use std::process::{Command, Output, Stdio};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");

fn cli(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(BINARY)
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

fn rows(output: &Output, tag: &str) -> Vec<String> {
    std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .filter(|line| line.split('\t').next() == Some(tag))
        .map(str::to_owned)
        .collect()
}

fn capture(script: &str) -> Output {
    cli(script, &["--capture-cli"])
}

#[test]
fn version_one_minimal_record_is_a_fixed_consumer_vector() {
    let output = capture("(assert true)(check-sat)");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        std::str::from_utf8(&output.stdout).unwrap(),
        concat!(
            "axiom-smt-cli-capture\t1\n",
            "input\t2861737365727420747275652928636865636b2d73617429\n",
            "event\t0\taccepted\t617373657274\t0\t1\t1\t\t28617373657274207472756529\n",
            "event\t1\taccepted\t636865636b2d736174\t1\t2\t0\t\t28636865636b2d73617429\n",
            "query\t0\t1\t2\t1\t-\t0\n",
            "qassert\t0\t1\t-\t0\t74727565\t\n",
            "qterm\t0\t0\tbool:1\t0\t\n",
            "end\tcomplete\t1\n"
        )
    );
}

#[test]
fn file_and_stdin_capture_the_same_exact_input() {
    let script = "; comment with é\n(assert true)\n(check-sat)\n";
    let path = std::env::temp_dir().join(format!("axiom-capture-{}.smt2", std::process::id()));
    fs::write(&path, script).unwrap();
    let file = Command::new(BINARY)
        .arg("--capture-cli")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    let stdin = capture(script);
    assert!(file.status.success(), "{file:?}");
    assert_eq!(file.stdout, stdin.stdout);
    assert!(std::str::from_utf8(&file.stdout)
        .unwrap()
        .lines()
        .nth(1)
        .unwrap()
        .starts_with("input\t3b20636f6d6d656e74207769746820c3a9"));
}

#[test]
fn malformed_file_and_stdin_capture_have_the_same_stable_error() {
    let script = "(assert";
    let path = std::env::temp_dir().join(format!(
        "axiom-capture-malformed-{}.smt2",
        std::process::id()
    ));
    fs::write(&path, script).unwrap();
    let file = Command::new(BINARY)
        .arg("--capture-cli")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    let stdin = capture(script);
    assert!(!file.status.success());
    assert!(!stdin.status.success());
    assert_eq!(file.stdout, stdin.stdout);
    assert!(std::str::from_utf8(&file.stdout)
        .unwrap()
        .ends_with("end\tincomplete\t0\n"));
}

#[test]
fn captures_actual_dispatch_and_expanded_query_without_solver_result() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun p (Bool) Bool)(define-fun id ((x U)) U x)(define-fun flag () Bool (p true))(assert (! (= (ite flag (f (id a)) b) b) :named goal))(check-sat-assuming (flag flag (not flag)))(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)";
    let first = capture(script);
    let second = capture(script);
    assert!(first.status.success(), "{first:?}");
    assert_eq!(first.stdout, second.stdout);
    assert!(first.stderr.is_empty());
    let output = std::str::from_utf8(&first.stdout).unwrap();
    assert!(output.starts_with("axiom-smt-cli-capture\t1\ninput\t"));
    assert!(output.ends_with("end\tcomplete\t2\n"));
    assert_eq!(rows(&first, "query").len(), 2);
    assert_eq!(rows(&first, "qdef").len(), 4);
    assert_eq!(rows(&first, "qassume").len(), 3);
    assert!(rows(&first, "qassert")[0].contains("\t676f616c\t"));
    assert!(rows(&first, "qterm")
        .iter()
        .any(|row| row.contains("\tite\t")));
    assert!(rows(&first, "qterm")
        .iter()
        .any(|row| row.contains("\tapply:")));
    assert!(!output
        .lines()
        .any(|line| ["sat", "unsat", "unknown"].contains(&line)));
    let normal = cli("(declare-const p Bool)(assert p)(check-sat)", &[]);
    assert!(normal.status.success(), "{normal:?}");
    assert_eq!(normal.stdout, b"sat\n");
}

#[test]
fn scope_reset_and_redeclaration_keep_source_identity() {
    let script = "(push 1)(declare-const z Bool)(assert z)(check-sat)(pop 1)(declare-const z Bool)(check-sat-assuming (z z (not z)))(reset-assertions)(declare-const z Bool)(check-sat)(reset)(declare-const z Bool)(check-sat)";
    let output = capture(script);
    assert!(output.status.success(), "{output:?}");
    let decls = rows(&output, "qdecl");
    assert_eq!(decls.len(), 4);
    assert!(decls[0].starts_with("qdecl\t0\t1\t"));
    assert!(decls[1].starts_with("qdecl\t1\t2\t"));
    assert!(decls[2].starts_with("qdecl\t2\t3\t"));
    assert!(decls[3].starts_with("qdecl\t3\t4\t"));
    assert_eq!(rows(&output, "qassume").len(), 3);
    assert_eq!(rows(&output, "qassert").len(), 1);
}

#[test]
fn sort_redeclaration_after_reset_uses_next_source_id() {
    let output = capture(
        "(declare-sort U 0)(declare-const a U)(check-sat)(reset)(declare-sort U 0)(declare-const a U)(check-sat)",
    );
    assert!(output.status.success(), "{output:?}");
    let sorts = rows(&output, "qsort");
    assert_eq!(sorts, ["qsort\t0\t1\t55", "qsort\t1\t2\t55"]);
}

#[test]
fn definition_then_mutation_preserves_observed_generation_transitions() {
    let script =
        "(declare-const p Bool)(define-fun flag () Bool p)(check-sat)(assert flag)(check-sat)";
    let output = capture(script);
    assert!(output.status.success(), "{output:?}");
    let events = rows(&output, "event");
    let fields: Vec<Vec<&str>> = events
        .iter()
        .map(|line| line.split('\t').collect())
        .collect();
    assert_eq!((fields[1][4], fields[1][5]), ("1", "2"));
    assert_eq!((fields[2][4], fields[2][5]), ("2", "3"));
    assert_eq!((fields[3][4], fields[3][5]), ("3", "4"));
    assert_eq!((fields[4][4], fields[4][5]), ("4", "5"));
    let queries = rows(&output, "query");
    let first: Vec<&str> = queries[0].split('\t').collect();
    let second: Vec<&str> = queries[1].split('\t').collect();
    assert_eq!((first[3], first[4]), ("3", "2"));
    assert_eq!((second[3], second[4]), ("5", "4"));
    assert_ne!(
        rows(&output, "qassert"),
        rows(
            &capture("(declare-const p Bool)(define-fun flag () Bool p)(check-sat)(check-sat)"),
            "qassert"
        )
    );
    assert_ne!(rows(&output, "event"), rows(&capture("(define-fun flag () Bool true)(declare-const p Bool)(check-sat)(assert flag)(check-sat)"), "event"));
}

#[test]
fn rejected_unsupported_and_result_dependent_commands_leave_incomplete_record() {
    let script = "(declare-const p Bool)(set-logic QF_UF)(set-option :produce-models true)(set-option :unknown true)(get-model)(check-sat)";
    let output = capture(script);
    assert!(!output.status.success());
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(text.ends_with("end\tincomplete\t1\n"));
    assert!(text.contains("\trejected\t"));
    assert!(text.contains("\tunsupported\t"));
    assert!(text.contains("\tresult-dependent\t"));
    assert!(!text
        .lines()
        .any(|line| ["sat", "unsat", "unknown"].contains(&line)));
    let no_check = capture("(declare-const p Bool)");
    assert!(!no_check.status.success());
    assert!(std::str::from_utf8(&no_check.stdout)
        .unwrap()
        .contains("gap\t1\t"));
    let malformed = capture("(assert");
    assert!(!malformed.status.success());
    assert!(std::str::from_utf8(&malformed.stdout)
        .unwrap()
        .contains("gap\t0\t"));
}

#[test]
fn statistics_request_is_result_dependent() {
    let output = capture("(assert true)(check-sat)(get-info :all-statistics)");
    assert!(!output.status.success());
    let text = std::str::from_utf8(&output.stdout).unwrap();
    assert!(text.contains("\tresult-dependent\t"), "{text}");
    assert!(text.ends_with("end\tincomplete\t1\n"), "{text}");
}

#[test]
fn check_limits_remain_outside_typed_term_identity() {
    let plain = capture("(assert true)(check-sat)");
    let timed = capture("(set-option :timeout 25)(assert true)(check-sat)");
    assert!(plain.status.success());
    assert!(timed.status.success());
    assert_eq!(
        rows(&plain, "qterm")[0]
            .split('\t')
            .skip(2)
            .collect::<Vec<_>>(),
        rows(&timed, "qterm")[0]
            .split('\t')
            .skip(2)
            .collect::<Vec<_>>()
    );
    assert_eq!(rows(&timed, "query")[0].split('\t').nth(5), Some("25"));
}

#[test]
fn changed_assertion_and_assumption_order_change_typed_rows() {
    let prefix = "(declare-const p Bool)(declare-const q Bool)";
    let left = capture(&format!(
        "{prefix}(assert p)(assert q)(check-sat-assuming (p q (not p)))"
    ));
    let right = capture(&format!(
        "{prefix}(assert q)(assert p)(check-sat-assuming (q p (not p)))"
    ));
    assert!(left.status.success());
    assert!(right.status.success());
    assert_ne!(rows(&left, "qassert"), rows(&right, "qassert"));
    assert_ne!(rows(&left, "qassume"), rows(&right, "qassume"));
}

#[test]
fn source_definition_registration_is_distinct_from_expanded_dag() {
    let defined = capture("(define-fun flag () Bool true)(assert flag)(check-sat)");
    let direct = capture("(assert true)(check-sat)");
    assert!(defined.status.success());
    assert!(direct.status.success());
    let defined_terms = rows(&defined, "qterm");
    let direct_terms = rows(&direct, "qterm");
    assert_eq!(defined_terms.len(), 1);
    assert_eq!(
        defined_terms[0].split('\t').skip(2).collect::<Vec<_>>(),
        direct_terms[0].split('\t').skip(2).collect::<Vec<_>>()
    );
    assert_ne!(rows(&defined, "event"), rows(&direct, "event"));
    assert_eq!(rows(&defined, "qdef").len(), 1);
    assert!(rows(&direct, "qdef").is_empty());
}

#[test]
fn sort_alias_capture_keeps_canonical_sort_identity() {
    let output = capture("(declare-sort U 0)(define-sort A () U)(define-sort Flag () Bool)(declare-const a A)(check-sat)(push 1)(define-sort Local () A)(declare-const b Local)(check-sat)(pop 1)(define-sort Local () Bool)(check-sat)");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        rows(&output, "qsort"),
        ["qsort\t0\t1\t55", "qsort\t1\t1\t55", "qsort\t2\t1\t55"]
    );
    assert!(std::str::from_utf8(&output.stdout)
        .unwrap()
        .ends_with("end\tcomplete\t3\n"));
}
