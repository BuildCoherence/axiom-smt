//! Queries whose symmetric assertions differ only by folded spellings keep their answers through
//! the public session and the command line, with and without proofs.

use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CheckLimits, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, Session};

#[path = "support/checked_symmetry_folds.rs"]
mod checked_symmetry_folds;

fn configs() -> Vec<SessionConfig> {
    let mut configs = vec![SessionConfig::default()];
    if cfg!(feature = "proofs") {
        configs.push(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        });
    }
    configs
}

fn answers(session: &mut Session, script: &str) -> Vec<CheckStatus> {
    let mut reader = SExprReader::new("orbit-normal-verify.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            answers.push(session.check_prepared(prepared).unwrap());
        }
    }
    answers
}

#[test]
fn public_symmetry_checks_accept_boolean_folds_inside_uf_arguments() {
    for config in configs() {
        for &(name, script, expected) in checked_symmetry_folds::CASES {
            let mut session = Session::try_with_config(config).unwrap();
            let expected = expected
                .iter()
                .map(|status| match *status {
                    "sat" => CheckStatus::Sat,
                    "unsat" => CheckStatus::Unsat,
                    _ => panic!("invalid expectation"),
                })
                .collect::<Vec<_>>();
            assert_eq!(answers(&mut session, script), expected, "{name}");
            assert_eq!(
                session.current_model_handle().is_some(),
                expected.last() == Some(&CheckStatus::Sat),
                "{name}"
            );
            assert!(!session.is_unusable(), "{name}");
        }
    }
}

#[test]
fn folded_boolean_arguments_beside_symmetric_ranges_reach_public_answers() {
    let mut modes = vec![vec![], vec!["--competition"]];
    if cfg!(feature = "proofs") {
        modes.push(vec!["--proofs"]);
        modes.push(vec!["--competition", "--proofs"]);
    }
    for &(name, script, expected) in checked_symmetry_folds::CASES {
        let stdout = expected
            .iter()
            .map(|status| format!("{status}\n"))
            .collect::<String>();
        for args in &modes {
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
            let output = child.wait_with_output().unwrap();
            assert!(output.status.success(), "{name} {args:?}: {output:?}");
            assert_eq!(
                output.stdout,
                stdout.as_bytes(),
                "{name} {args:?}: {output:?}"
            );
            assert!(output.stderr.is_empty(), "{name} {args:?}: {output:?}");
        }
    }
}
