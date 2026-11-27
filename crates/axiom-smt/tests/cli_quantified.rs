//! The quantified logic UF through the command line. A script answers `unsat`
//! only when the quantified checker accepted its refutation, so a build
//! without the checker answers `unknown`. SAT requires a checked finite model.
//! The reference fixtures carry the statuses two other solvers agree on.

use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Output, Stdio};

const FIXTURES: &str = "tests/fixtures/quantified-certification";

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

/// What the build answers for a refuted script.
fn refuted() -> &'static str {
    if cfg!(feature = "certify") {
        "unsat"
    } else {
        "unknown"
    }
}

/// Each reference fixture with the status both reference solvers report,
/// its bytes checked against the recorded digest.
fn references() -> Vec<(String, String, String)> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let mut fixtures = Vec::new();
    for table in ["check-statuses.tsv", "manifest.tsv", "public-statuses.tsv"] {
        let text = std::fs::read_to_string(directory.join(table)).unwrap();
        for line in text.lines().filter(|line| !line.starts_with('#')).skip(1) {
            let fields: Vec<&str> = line.split('\t').collect();
            assert_eq!(fields.len(), 5, "{table}: {line}");
            assert!(
                fields[3] == fields[2] && fields[4] == fields[2],
                "{table}: the references disagree: {line}"
            );
            let path = directory.join(fields[0]);
            let digest = Command::new("sha256sum").arg(&path).output().unwrap();
            assert_eq!(
                String::from_utf8(digest.stdout).unwrap().split(' ').next(),
                Some(fields[1]),
                "{table}: {}",
                fields[0]
            );
            let script = std::fs::read_to_string(&path).unwrap();
            fixtures.push((fields[0].to_owned(), fields[2].to_owned(), script));
        }
    }
    fixtures
}

#[test]
fn reference_scripts_answer_unsat_exactly_where_the_references_do() {
    let fixtures = references();
    assert_eq!(fixtures.len(), 15);
    for args in [&[][..], &["--competition"][..]] {
        for (name, status, script) in &fixtures {
            let output = transcript(script, args);
            assert!(output.status.success(), "{name} {args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{name} {args:?}: {output:?}");
            let expected = if status == "unsat" {
                refuted()
            } else if cfg!(feature = "certify") {
                "sat"
            } else {
                "unknown"
            };
            assert_eq!(
                String::from_utf8_lossy(&output.stdout),
                format!("{expected}\n"),
                "{name} {args:?}"
            );
        }
    }
}

#[test]
fn a_check_exposes_a_reason_only_when_it_is_undecided() {
    let output = transcript(
        "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
         (assert (exists ((x U)) (P x)))(check-sat)(get-info :reason-unknown)",
        &[],
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        if cfg!(feature = "certify") {
            "sat\n(error \":reason-unknown requires a current unknown result\")\n"
        } else {
            "unknown\n(:reason-unknown incomplete)\n"
        }
    );
}

#[test]
fn an_infinite_only_model_stays_unknown_with_a_named_reason() {
    let output = transcript(
        "(set-logic UF)(declare-sort U 0)(declare-fun f (U) U)(declare-fun a () U)
         (assert (forall ((x U)) (not (= (f x) a))))
         (assert (forall ((x U)(y U)) (=> (= (f x) (f y)) (= x y))))
         (check-sat)(get-info :reason-unknown)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "unknown\n(:reason-unknown incomplete)\n"
    );
}

#[test]
fn a_model_query_of_a_quantified_term_is_refused_and_the_model_stays() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic UF)(declare-sort U 0)\
         (declare-fun a () U)(declare-fun P (U) Bool)(assert (P a))(check-sat)\
         (get-value ((forall ((x U)) (P x))))(get-value ((P a)))",
        &[],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines[0], "sat", "{stdout}");
    assert!(
        lines[1].starts_with("(error") && lines[1].contains("UnsupportedModelQuery"),
        "{stdout}"
    );
    assert_eq!(lines[2], "(((P a) true))", "{stdout}");
}

#[cfg(feature = "certify")]
#[test]
fn selecting_uf_keeps_the_options_set_before_it() {
    let output = transcript(
        "(set-option :produce-unsat-cores true)(set-logic UF)(get-option :produce-unsat-cores)",
        &[],
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "true\n");
}

#[cfg(feature = "certify")]
#[test]
fn a_quantified_unsat_releases_the_checked_full_name_list() {
    let output = transcript(
        "(set-option :produce-unsat-cores true)(set-logic UF)(declare-sort U 0)\
         (declare-fun P (U) Bool)(declare-fun a () U)(assert (! (forall ((x U)) (P x)) :named f))\
         (assert (! (not (P a)) :named g))(check-sat)(get-unsat-core)",
        &[],
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "unsat\n(f g)\n");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn quantified_syntax_is_refused_under_qf_uf() {
    let output = transcript(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun P (U) Bool)\
         (assert (forall ((x U)) (P x)))(check-sat)",
        &[],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.starts_with("(error") && stdout.contains("Unsupported(Quantifier)"),
        "{stdout}"
    );
    assert!(!stdout.contains("unsat"), "{stdout}");
}

#[test]
fn the_cli_capture_refuses_a_quantified_check() {
    let hex = |text: &str| -> String { text.bytes().map(|byte| format!("{byte:02x}")).collect() };
    let output = transcript(
        "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
         (assert (forall ((x U)) (P x)))(check-sat)",
        &["--capture-cli"],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    // The check is a gap with the named refusal, and no query record.
    let refusal = format!(
        "\t{}\t{}",
        hex("check-record"),
        hex("quantified syntax is not captured")
    );
    assert!(
        stdout
            .lines()
            .any(|line| line.starts_with("gap\t") && line.ends_with(&refusal)),
        "{stdout}"
    );
    assert!(
        !stdout.lines().any(|line| line.starts_with("query\t")),
        "{stdout}"
    );
}

#[cfg(feature = "proofs")]
#[test]
fn proof_mode_refuses_uf_with_a_named_error() {
    let output = transcript(
        "(set-logic UF)(declare-sort U 0)(declare-fun P (U) Bool)\
         (assert (forall ((x U)) (P x)))(check-sat)",
        &["--proofs"],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let first = stdout.lines().next().unwrap();
    assert!(
        first.starts_with("(error") && first.contains("UnsupportedProofLogic(Uf)"),
        "{stdout}"
    );
    assert!(!stdout.contains("unsat"), "{stdout}");

    // The refused logic is the script's only error, and it fails the run.
    let output = transcript("(set-logic UF)(check-sat)", &["--proofs"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("UnsupportedProofLogic(Uf)"), "{stdout}");
    assert!(!output.status.success(), "{stdout}");
}
