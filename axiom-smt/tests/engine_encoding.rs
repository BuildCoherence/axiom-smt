use std::io::Write;
use std::process::{Command, Stdio};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");

#[path = "../src/engine/encode/tests/cases.rs"]
mod encoding_cases;
use encoding_cases::CASES;

fn run(script: &str) -> String {
    let mut child = Command::new(BINARY)
        .arg("--competition")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap()
}

#[test]
fn encoding_paths_agree_with_reference_solvers() {
    for (name, script, expected) in CASES {
        let output = run(&format!(
            "(set-option :produce-models true)(set-logic QF_UF){script}(check-sat)"
        ));
        assert_eq!(output.trim(), *expected, "{name}");
    }
}

#[test]
fn satisfiable_encodings_render_models() {
    for (name, script, expected) in CASES {
        if *expected != "sat" {
            continue;
        }
        let output = run(&format!(
            "(set-option :produce-models true)(set-logic QF_UF){script}(check-sat)(get-model)"
        ));
        assert!(output.starts_with("sat\n("), "{name}: {output}");
    }
}

#[test]
fn symmetry_original_queries_match_recorded_statuses_and_render_models() {
    for (name, script, expected) in encoding_cases::SYMMETRY_CASES {
        let output = run(&format!("(set-option :produce-models true){script}"));
        assert_eq!(output.trim(), *expected, "{name}");
        if *expected == "sat" {
            let output = run(&format!(
                "(set-option :produce-models true){script}(get-model)"
            ));
            assert!(output.starts_with("sat\n("), "{name}: {output}");
        }
    }
}
