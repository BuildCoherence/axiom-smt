use axiom_smt::check_control::StopReason;
use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, Session, UnknownReason};
use std::time::Duration;

#[allow(
    dead_code,
    reason = "Public checks share the encoding and symmetry corpus."
)]
#[path = "../src/engine/encode/tests/cases.rs"]
mod cases;

#[path = "support/qf_uf.rs"]
mod qf_uf;

fn load(session: &mut Session, script: &str) -> Vec<CheckStatus> {
    let mut reader = SExprReader::new("certify-public.smt2");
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

#[test]
fn public_selected_encodings_and_original_proof_modes_accept_valid_evidence() {
    for config in configs() {
        for &(name, body, expected) in cases::CASES {
            let mut session = Session::try_with_config(config).unwrap();
            let answers = load(&mut session, &format!("(set-logic QF_UF){body}(check-sat)"));
            assert_eq!(
                answers,
                [if expected == "sat" {
                    CheckStatus::Sat
                } else {
                    CheckStatus::Unsat
                }],
                "{name}"
            );
            assert_eq!(
                session.current_model_handle().is_some(),
                expected == "sat",
                "{name}"
            );
        }
        for &(name, script, expected) in cases::SYMMETRY_CASES {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(
                load(&mut session, script),
                [if expected == "sat" {
                    CheckStatus::Sat
                } else {
                    CheckStatus::Unsat
                }],
                "{name}"
            );
            if config.proof_mode == ProofMode::Disabled {
                let stats = session.check_stats().unwrap().to_string();
                assert!(
                    qf_uf::stat(&stats, "symmetry-clauses") > 0,
                    "{name}: {stats}"
                );
            }
        }
    }
}

#[test]
fn public_selected_resource_stops_keep_their_causes_and_recover() {
    for config in configs() {
        let mut session = Session::try_with_config(config).unwrap();
        load(&mut session, "(assert false)");
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        for (limits, reason) in [
            (
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
                StopReason::Cancelled,
            ),
            (
                CheckLimits {
                    timeout: Some(Duration::ZERO),
                    ..CheckLimits::default()
                },
                StopReason::TimedOut,
            ),
        ] {
            assert_eq!(
                session.check(&[], limits),
                Ok(CheckStatus::Unknown(UnknownReason::Stopped(reason)))
            );
            assert!(session.current_model_handle().is_none());
            assert!(!session.is_unusable());
            assert_eq!(
                session.check(&[], CheckLimits::default()),
                Ok(CheckStatus::Unsat)
            );
        }
    }
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn public_session_fault_subprocess_matrix_vetoes_and_recovers() {
    for site in [
        "producer",
        "unfinished-root",
        "missing-transient",
        "final-conflict",
        "euf",
        "symmetry",
    ] {
        for original in [false, true]
            .into_iter()
            .filter(|original| !original || cfg!(feature = "proofs"))
        {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "public_session_fault_child", "--nocapture"])
                .env("AXIOM_SMT_TEST_CERTIFICATE", site)
                .env("AXIOM_SMT_CERTIFICATE_CHILD", site)
                .env(
                    "AXIOM_SMT_CERTIFICATE_ORIGINAL",
                    if original { "1" } else { "0" },
                )
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{site} original={original}: {output:?}"
            );
            assert!(
                String::from_utf8_lossy(&output.stdout).contains("CERTIFICATE_PUBLIC_CHILD_OK"),
                "{output:?}"
            );
        }
    }
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn public_session_fault_child() {
    let Ok(site) = std::env::var("AXIOM_SMT_CERTIFICATE_CHILD") else {
        return;
    };
    let original = std::env::var("AXIOM_SMT_CERTIFICATE_ORIGINAL").unwrap() == "1";
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: if original {
            ProofMode::Enabled
        } else {
            ProofMode::Disabled
        },
        ..SessionConfig::default()
    })
    .unwrap();
    let symbol = session.declare("stale", &[], session.bool_sort()).unwrap();
    let term = session.apply(symbol, &[]).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let model = session.current_model_handle().unwrap();
    assert!(session.get_value(model, term).is_ok());
    let script = match site.as_str() {
        "missing-transient" | "euf" => "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))",
        "symmetry" => cases::SYMMETRY_UNSAT.split("(check-sat-assuming").next().unwrap(),
        _ => "(assert false)",
    };
    load(&mut session, script);
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(if original {
            CheckStatus::Unsat
        } else {
            CheckStatus::Unknown(UnknownReason::CertificateRejected)
        }),
        "{site}"
    );
    assert!(session.current_model_handle().is_none());
    assert!(session.get_value(model, term).is_err());
    assert!(session.serialize_model(model).is_err());
    #[cfg(feature = "proofs")]
    if !original {
        assert!(session.write_current_unsat_proof(&mut Vec::new()).is_err());
    }
    assert!(!session.is_unusable());
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    session.push(1).unwrap();
    session.pop(1).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    session.reset_assertions().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session.reset().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    println!("CERTIFICATE_PUBLIC_CHILD_OK");
}

#[test]
fn public_folded_boolean_aliases_and_range_roots_accept() {
    for config in configs() {
        for (script, expected) in [
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-473.smt2"),
                vec![CheckStatus::Unsat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-948.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-950.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-381.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-984.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-853.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-902.smt2"),
                vec![CheckStatus::Sat; 7],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-975.smt2"),
                vec![CheckStatus::Sat; 1],
            ),
            (
                include_str!("fixtures/checked-boolean-aliases/seed-6814-902-original.smt2"),
                vec![CheckStatus::Sat; 7],
            ),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(load(&mut session, script), expected, "{script}");
            assert_eq!(
                session.current_model_handle().is_some(),
                expected.last() == Some(&CheckStatus::Sat)
            );
        }
    }
}

#[test]
fn public_symmetry_folds_accept_root_conflicts_and_preserve_scope_recovery() {
    for config in configs() {
        for (script, checks) in [
            (
                include_str!("fixtures/checked-symmetry-folds/mixed-7203.smt2"),
                2,
            ),
            (
                include_str!("fixtures/checked-symmetry-folds/mixed-7205.smt2"),
                1,
            ),
            (
                include_str!("fixtures/checked-symmetry-folds/incremental-7208.smt2"),
                2,
            ),
            (
                include_str!("fixtures/checked-symmetry-folds/duplicate-7203.smt2"),
                2,
            ),
            (
                include_str!("fixtures/checked-symmetry-folds/duplicate-7205.smt2"),
                1,
            ),
            (
                include_str!("fixtures/checked-symmetry-folds/nary-7208.smt2"),
                2,
            ),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(
                load(&mut session, script),
                vec![CheckStatus::Unsat; checks],
                "{script}"
            );
            assert!(session.current_model_handle().is_none());
            assert!(!session.is_unusable());
        }
        let mut session = Session::try_with_config(config).unwrap();
        let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const x U)(declare-const a U)(declare-const b U)
            (assert (or false (= x a) (= x b)))(check-sat)
            (push 1)(assert (distinct x a))(assert (distinct x b))(check-sat)
            (pop 1)(check-sat)(push 1)(assert (distinct a a))(check-sat)
            (pop 1)(assert (not (distinct b b)))(check-sat)";
        assert_eq!(
            load(&mut session, script),
            [
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Sat
            ]
        );
        assert!(session.current_model_handle().is_some());
        assert!(!session.is_unusable());
    }
}

#[test]
fn public_symmetry_answers_orbits_spelled_in_folded_normal_forms() {
    use CheckStatus::{Sat, Unsat};

    let directory = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/checked-symmetry-normal-forms/spellings"
    );
    let spellings = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            (
                path.display().to_string(),
                std::fs::read_to_string(path).unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(spellings.len(), 44);
    let unbroken: &[&str] = &[
        "03-notnot-range.smt2",
        "23-eq-true-range.smt2",
        "n1-range-under-notnot.smt2",
        "n2-range-demorgan.smt2",
        "n3-range-in-demorgan-root.smt2",
        "n5-range-and-notnot-conjunct.smt2",
    ];
    for config in configs() {
        for (name, script, expected) in [
            (
                "seed7610-4876-minimized",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7610-4876-minimized.smt2"),
                &[Sat, Sat, Unsat, Unsat, Unsat][..],
            ),
            (
                "seed7610-4876-original",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7610-4876-original.smt2"),
                &[Sat, Sat, Unsat, Unsat, Unsat],
            ),
            (
                "seed7602-7892-minimized",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7602-7892-minimized.smt2"),
                &[Unsat, Unsat, Unsat, Unsat],
            ),
            (
                "seed7606-9441-minimized",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7606-9441-minimized.smt2"),
                &[Unsat],
            ),
            (
                "seed7606-9441-original",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7606-9441-original.smt2"),
                &[Unsat],
            ),
            (
                "seed7608-1717-minimized",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7608-1717-minimized.smt2"),
                &[Unsat],
            ),
            (
                "seed7608-1717-original",
                include_str!("fixtures/checked-symmetry-normal-forms/seed7608-1717-original.smt2"),
                &[Unsat],
            ),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(load(&mut session, script), expected, "{name}");
            assert!(!session.is_unusable(), "{name}");
        }
        for (name, script) in &spellings {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(load(&mut session, script), [Sat], "{name}");
            assert!(session.current_model_handle().is_some(), "{name}");
            if config.proof_mode == ProofMode::Disabled {
                let stats = session.check_stats().unwrap().to_string();
                // BIND-INCUF-1: default now takes the checked route; symmetry follows the certify build.
                assert_eq!(
                    qf_uf::stat(&stats, "symmetry-clauses") == 0,
                    unbroken.iter().any(|spelling| name.ends_with(spelling)),
                    "{name}: {stats}"
                );
            }
        }
    }
}

#[test]
fn public_symmetry_accepts_a_clause_widened_by_a_skipped_restriction() {
    for config in configs() {
        for script in [
            include_str!("fixtures/checked-symmetry-wider-clause/plain.smt2"),
            include_str!("fixtures/checked-symmetry-wider-clause/folded.smt2"),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(load(&mut session, script), [CheckStatus::Sat], "{script}");
            assert!(session.current_model_handle().is_some());
            if config.proof_mode == ProofMode::Disabled {
                let stats = session.check_stats().unwrap().to_string();
                assert!(
                    qf_uf::stat(&stats, "symmetry-clauses") > 0,
                    "{script}: {stats}"
                );
            }
        }
    }
}

#[path = "support/checked_boolean_equality.rs"]
mod checked_boolean_equality;

#[test]
fn checked_boolean_equalities_preserve_models_and_split_adjudication() {
    for config in configs() {
        for &(name, script, expected) in checked_boolean_equality::CASES {
            let script = script
                .split("(get-model")
                .next()
                .unwrap()
                .split("(get-value")
                .next()
                .unwrap();
            let mut session = Session::try_with_config(config).unwrap();
            let status = if expected == "sat" {
                CheckStatus::Sat
            } else {
                CheckStatus::Unsat
            };
            assert_eq!(load(&mut session, script), [status], "{name}");
            if expected == "sat" {
                let model = session.current_model_handle().unwrap();
                assert!(
                    !session.serialize_model(model).unwrap().is_empty(),
                    "{name}"
                );
            } else {
                assert!(session.current_model_handle().is_none(), "{name}");
            }
        }
        for &(name, script, expected) in checked_boolean_equality::INCREMENTAL_CASES {
            let mut session = Session::try_with_config(config).unwrap();
            let expected = expected
                .iter()
                .map(|status| match *status {
                    "sat" => CheckStatus::Sat,
                    "unsat" => CheckStatus::Unsat,
                    _ => panic!("invalid adjudication"),
                })
                .collect::<Vec<_>>();
            assert_eq!(load(&mut session, script), expected, "{name}");
            assert!(session.current_model_handle().is_some(), "{name}");
        }
        for expression in ["(= true p)", "(= p true)", "(= false p)", "(= p false)"] {
            for positive in [false, true] {
                let expected = if expression.contains("false") {
                    !positive
                } else {
                    positive
                };
                let mut session = Session::try_with_config(config).unwrap();
                let script = format!("(declare-const p Bool)(declare-fun f (Bool) Bool)(assert {})(assert (f {expression}))(assert (not (f {})))(check-sat)", if positive { "p" } else { "(not p)" }, if expected { "true" } else { "false" });
                assert_eq!(
                    load(&mut session, &script),
                    [CheckStatus::Unsat],
                    "{script}"
                );
            }
        }
    }
}

#[path = "support/boolean_argument_folds.rs"]
mod boolean_argument_folds;

#[test]
fn boolean_arguments_beside_their_fold_spellings_keep_every_answer() {
    for config in configs() {
        let mut failures = Vec::new();
        for (name, script, expected) in boolean_argument_folds::cases() {
            let expected = expected
                .iter()
                .map(|status| match *status {
                    "sat" => CheckStatus::Sat,
                    "unsat" => CheckStatus::Unsat,
                    _ => panic!("invalid expectation"),
                })
                .collect::<Vec<_>>();
            let mut session = Session::try_with_config(config).unwrap();
            let answers = load(&mut session, &script);
            if answers != expected {
                failures.push(format!("{name}: {answers:?}"));
            }
            // Statistics are gone once a script pops its last check.
            if let Some(stats) = session.check_stats() {
                if config.proof_mode == ProofMode::Disabled {
                    assert_eq!(
                        qf_uf::stat(&stats.to_string(), "symmetry-clauses"),
                        0,
                        "{name}"
                    );
                }
            }
        }
        assert!(
            failures.is_empty(),
            "{} scripts: {failures:#?}",
            failures.len()
        );
    }
}

#[test]
fn checked_application_equalities_and_incremental_false_ranges_accept() {
    for config in configs() {
        for (script, expected) in [
            (
                include_str!("fixtures/checked-application-equality/mixed-7403.smt2"),
                vec![CheckStatus::Sat],
            ),
            (
                include_str!("fixtures/checked-application-equality/incremental-7402.smt2"),
                vec![CheckStatus::Unsat; 3],
            ),
            (
                include_str!(
                    "fixtures/checked-application-equality/incremental-7402-distinct.smt2"
                ),
                vec![CheckStatus::Unsat; 3],
            ),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            assert_eq!(load(&mut session, script), expected, "{script}");
            assert!(!session.is_unusable());
            if expected.last() == Some(&CheckStatus::Sat) {
                let model = session.current_model_handle().unwrap();
                assert!(!session.serialize_model(model).unwrap().is_empty());
            } else {
                assert!(session.current_model_handle().is_none());
            }
        }
        for expression in [
            "(= true (p a))",
            "(= (p a) true)",
            "(= false (p a))",
            "(= (p a) false)",
        ] {
            for positive in [false, true] {
                let value = positive != expression.contains("false");
                let script = format!("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun p (U) Bool)(declare-fun f (Bool) U)(assert (= a b))(assert {})(assert (distinct (f {expression}) (f {value})))(check-sat)", if positive { "(p b)" } else { "(not (p b))" });
                let mut session = Session::try_with_config(config).unwrap();
                assert_eq!(
                    load(&mut session, &script),
                    [CheckStatus::Unsat],
                    "{script}"
                );
                assert!(session.current_model_handle().is_none());
            }
        }
        let mut session = Session::try_with_config(config).unwrap();
        let script = "(declare-sort U 0)(declare-sort V 0)(declare-const a V)(declare-const x U)(declare-const b U)(declare-const c U)(declare-fun m (V) U)(define-fun n ((a V)) U x)
            (assert (= x b))(assert (= x b))(assert (= b c))(check-sat)
            (push 1)(assert false)(assert (or (= (n a) b) (= (n a) c)))(check-sat)(check-sat)
            (pop 1)(check-sat)(push 1)(assert (distinct (m a) x))(check-sat)(pop 1)(check-sat)";
        assert_eq!(
            load(&mut session, script),
            [
                CheckStatus::Sat,
                CheckStatus::Unsat,
                CheckStatus::Unsat,
                CheckStatus::Sat,
                CheckStatus::Sat,
                CheckStatus::Sat
            ]
        );
        assert!(session.current_model_handle().is_some());
        assert!(!session.is_unusable());
    }
}

#[test]
fn checked_folded_boolean_congruence_preserves_sign_and_scope() {
    for config in configs() {
        for (argument, target, expected) in [
            ("(not true)", "false", CheckStatus::Unsat),
            ("(not true)", "true", CheckStatus::Sat),
            ("(not false)", "true", CheckStatus::Unsat),
            ("(not false)", "false", CheckStatus::Sat),
            ("(not (not true))", "true", CheckStatus::Unsat),
            ("(not (not false))", "false", CheckStatus::Unsat),
        ] {
            let mut session = Session::try_with_config(config).unwrap();
            let script = format!("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)(declare-fun f (Bool U) U)(assert (or (= x a) (= x b)))(check-sat)(push 1)(assert (not (= (f {argument} b) (f {target} b))))(check-sat)(pop 1)(check-sat)");
            assert_eq!(
                load(&mut session, &script),
                [CheckStatus::Sat, expected, CheckStatus::Sat],
                "{argument} {target}"
            );
            let model = session.current_model_handle().unwrap();
            assert!(!session.serialize_model(model).unwrap().is_empty());
        }
    }
}
