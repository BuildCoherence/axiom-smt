#![cfg(all(feature = "certify", feature = "test-panic-injection"))]

use axiom_smt::reader::{ReadOutcome, SExprKind, SExprReader};
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
#[ignore = "fuzz_certifier.py supplies the pinned CLI, query, and fault"]
fn fuzz_certifier_cli_input() {
    let path = std::env::var("AXIOM_FUZZ_INPUT").unwrap();
    let fault = std::env::var("AXIOM_FUZZ_FAULT").unwrap();
    let binary = std::env::var("AXIOM_FUZZ_CLI").unwrap();
    let input = std::fs::read(&path).unwrap();
    let mut reader = SExprReader::new(path);
    reader.feed(&input).unwrap();
    reader.finish();
    let mut script = Vec::new();
    let mut checks = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let SExprKind::List(items) = &form.kind else {
            panic!("expected command");
        };
        let SExprKind::Atom(command) = &items[0].kind else {
            panic!("expected command name");
        };
        if command.text == "exit" {
            continue;
        }
        let source = &input[form.span.start..form.span.end];
        script.extend_from_slice(source);
        script.push(b'\n');
        if matches!(command.text.as_str(), "check-sat" | "check-sat-assuming") {
            checks += 1;
            if fault.starts_with("unsat-") {
                script.extend_from_slice(b"(get-info :reason-unknown)\n");
            }
            script.extend_from_slice(source);
            script.push(b'\n');
        }
    }
    assert_eq!(checks, 1);
    let mut child = Command::new(binary)
        .env(
            "AXIOM_SMT_TEST_CERTIFICATE",
            if fault == "clean" { "" } else { &fault },
        )
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&script).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.stderr.is_empty(), "{output:?}");
    let (label, recovery) = match fault.as_str() {
        "clean" => match output.stdout.as_slice() {
            b"sat\nsat\n" => ("sat", "sat"),
            b"unsat\nunsat\n" => ("unsat", "unsat"),
            b"unknown\nsat\n" | b"unknown\nunsat\n" => {
                panic!("unmodified public CLI was inconclusive: {output:?}")
            }
            _ => panic!("unexpected clean CLI transcript: {output:?}"),
        },
        "sat-model" => {
            assert_eq!(
                output.stdout, b"(error \"internal solver error: OriginalEvaluation\")\nsat\n",
                "{output:?}"
            );
            ("model-rejected", "sat")
        }
        "unsat-dropped-edge" | "unsat-wrong-argument" | "unsat-stale-literal" => {
            assert_eq!(
                output.stdout, b"unknown\n(:reason-unknown certificate-rejected)\nunsat\n",
                "{output:?}"
            );
            ("unsat-rejected", "unsat")
        }
        _ => panic!("unknown fault: {fault}"),
    };
    assert_eq!(output.status.success(), fault != "sat-model", "{output:?}");
    println!("CERTIFIER_RESULT\t{fault}\t{label}\t{recovery}");
}
