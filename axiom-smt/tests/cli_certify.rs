use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

#[path = "support/qf_uf.rs"]
mod qf_uf;

#[cfg(any(
    feature = "proofs",
    not(all(feature = "certify", feature = "test-panic-injection"))
))]
const SITES: &str = "producer,unfinished-root,missing-transient,final-conflict,euf,symmetry";
const EUF: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)";

fn transcript(script: &str, args: &[&str], sites: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .env("AXIOM_SMT_TEST_CERTIFICATE", sites)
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

fn golden(script: &str, args: &[&str], sites: &str, expected: &str, succeeds: bool) {
    let output = transcript(script, args, sites);
    assert_eq!(
        output.status.success(),
        succeeds,
        "{sites} {args:?}: {output:?}"
    );
    assert_eq!(
        output.stdout,
        expected.as_bytes(),
        "{sites} {args:?}: {output:?}"
    );
    assert!(output.stderr.is_empty(), "{sites} {args:?}: {output:?}");
}

#[test]
fn public_cli_encodings_are_accepted_without_faults() {
    for args in [&[][..], &["--competition"][..]] {
        for &(name, fixture, status) in cases::CASES {
            let script = format!("{fixture}(check-sat)");
            let expected = format!("{status}\n");
            let output = transcript(&script, args, "");
            assert!(output.status.success(), "{name} {args:?}: {output:?}");
            assert_eq!(
                output.stdout,
                expected.as_bytes(),
                "{name} {args:?}: {output:?}"
            );
            assert!(output.stderr.is_empty(), "{name} {args:?}: {output:?}");
        }
        for &(name, fixture, status) in cases::SYMMETRY_CASES {
            golden(fixture, args, "", &format!("{status}\n"), true);
            let output = transcript(&format!("{fixture}(get-info :all-statistics)"), args, "");
            assert!(output.status.success(), "{name} {args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{name} {args:?}: {output:?}");
            let stdout = String::from_utf8(output.stdout).unwrap();
            let (answer, stats) = stdout.split_once('\n').unwrap();
            assert_eq!(answer, status, "{name} {args:?}: {stdout}");
            assert!(
                qf_uf::stat(stats, "symmetry-clauses") > 0,
                "{name} {args:?}: {stdout}"
            );
        }
    }
}

#[test]
fn folded_boolean_uf_arguments_reach_public_sat_answer() {
    for script in [
        include_str!("fixtures/checked-boolean-uf-alias/case-01.smt2"),
        include_str!("fixtures/checked-boolean-uf-alias/case-02.smt2"),
        include_str!("fixtures/checked-boolean-uf-alias/case-03.smt2"),
    ] {
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", "sat\n", true);
        }
    }
}

#[test]
fn folded_equality_ranges_with_root_false_reach_public_unsat_answer() {
    for (script, expected) in [
        (
            include_str!("fixtures/checked-symmetry-folds/mixed-7203.smt2"),
            "unsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-folds/mixed-7205.smt2"),
            "unsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-folds/incremental-7208.smt2"),
            "unsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-folds/duplicate-7203.smt2"),
            "unsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-folds/duplicate-7205.smt2"),
            "unsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-folds/nary-7208.smt2"),
            "unsat\nunsat\n",
        ),
    ] {
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", expected, true);
        }
        #[cfg(feature = "proofs")]
        for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
            golden(script, args, "", expected, true);
        }
    }
}

#[test]
fn orbits_spelled_in_folded_normal_forms_reach_public_answers() {
    for (script, expected) in [
        (
            include_str!("fixtures/checked-symmetry-normal-forms/seed7610-4876-minimized.smt2"),
            "sat\nsat\nunsat\nunsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-normal-forms/seed7610-4876-original.smt2"),
            "sat\nsat\nunsat\nunsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-normal-forms/seed7602-7892-minimized.smt2"),
            "unsat\nunsat\nunsat\nunsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-normal-forms/seed7606-9441-minimized.smt2"),
            "unsat\n",
        ),
        (
            include_str!("fixtures/checked-symmetry-normal-forms/seed7608-1717-minimized.smt2"),
            "unsat\n",
        ),
    ] {
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", expected, true);
        }
        #[cfg(feature = "proofs")]
        for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
            golden(script, args, "", expected, true);
        }
    }
}

#[test]
fn orbit_clause_widened_by_a_skipped_restriction_reaches_public_sat_answer() {
    for script in [
        include_str!("fixtures/checked-symmetry-wider-clause/plain.smt2"),
        include_str!("fixtures/checked-symmetry-wider-clause/folded.smt2"),
    ] {
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", "sat\n", true);
        }
        #[cfg(feature = "proofs")]
        for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
            golden(script, args, "", "sat\n", true);
        }
    }
}

#[cfg(not(all(feature = "certify", feature = "test-panic-injection")))]
#[test]
fn certificate_fault_environment_is_inert_without_both_features() {
    for args in [&[][..], &["--competition"][..]] {
        golden(
            "(assert false)(check-sat)(check-sat)",
            args,
            SITES,
            "unsat\nunsat\n",
            true,
        );
        golden(EUF, args, SITES, "unsat\n", true);
    }
}

#[cfg(feature = "proofs")]
#[test]
fn original_proof_runtime_ignores_certificate_faults() {
    for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
        golden(
            "(assert false)(check-sat)(check-sat)(reset)(assert false)(check-sat)",
            args,
            SITES,
            "unsat\nunsat\nunsat\n",
            true,
        );
        golden(EUF, args, SITES, "unsat\n", true);
    }
}

#[path = "../src/engine/encode/tests/cases.rs"]
mod cases;

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
fn faults() -> [(&'static str, &'static str); 6] {
    [
        ("producer", "(assert false)(check-sat)"),
        ("unfinished-root", "(assert false)(check-sat)"),
        ("missing-transient", EUF),
        ("final-conflict", "(assert false)(check-sat)"),
        ("euf", EUF),
        ("symmetry", cases::SYMMETRY_CASES[1].1),
    ]
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn public_certificate_faults_report_exact_cause_and_recover() {
    for (site, fixture) in faults() {
        let script = format!("{fixture}(get-info :reason-unknown)(check-sat)(reset-assertions)(check-sat)(reset)(assert false)(check-sat)");
        for args in [&[][..], &["--competition"][..]] {
            golden(
                &script,
                args,
                site,
                "unknown\n(:reason-unknown certificate-rejected)\nunsat\nsat\nunsat\n",
                true,
            );
        }
    }
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn veto_exposes_no_model_value_core_or_proof() {
    let script = "(set-option :produce-models true)(declare-const p Bool)(assert false)(check-sat)(get-info :reason-unknown)(get-model)(get-value (p))(get-unsat-core)(get-proof)(check-sat)";
    golden(script, &[], "producer", "unknown\n(:reason-unknown certificate-rejected)\n(error \"no current sat model\")\n(error \"no current sat model\")\n(error \":produce-unsat-cores is false\")\nunsupported\nunsat\n", false);
    for (request, denial) in [
        ("(get-model)", "(error \"command failed\")\n"),
        ("(get-value (p))", "(error \"command failed\")\n"),
        ("(get-unsat-core)", "(error \"command failed\")\n"),
        ("(get-proof)", "unsupported\n"),
    ] {
        golden(
            &format!("(set-option :produce-models true)(declare-const p Bool)(assert false)(check-sat)(get-info :reason-unknown){request}(check-sat)"),
            &["--competition"],
            "producer",
            &format!("unknown\n(:reason-unknown certificate-rejected)\n{denial}"),
            false,
        );
    }
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn veto_recovers_across_scopes_assumptions_and_reset() {
    let script = "(declare-const p Bool)(push 1)(assert (not p))(check-sat-assuming (p))(get-info :reason-unknown)(check-sat-assuming (p))(pop 1)(check-sat-assuming (p))(reset-assertions)(check-sat)(reset)(assert false)(check-sat)";
    for args in [&[][..], &["--competition"][..]] {
        golden(
            script,
            args,
            "producer",
            "unknown\n(:reason-unknown certificate-rejected)\nunsat\nsat\nsat\nunsat\n",
            true,
        );
    }
}

#[cfg(all(feature = "certify", feature = "test-panic-injection"))]
#[test]
fn competition_incremental_veto_preserves_profile_and_recovery() {
    let prefix =
        "(set-option :print-success true)(set-logic QF_UF)(push 1)(assert false)(check-sat)";
    golden(
        &format!("{prefix}(check-sat)(pop 1)(check-sat)(exit)"),
        &["--competition=incremental"],
        "producer",
        "success\nsuccess\nsuccess\nsuccess\nunknown\nunsat\nsuccess\nsat\nsuccess\n",
        true,
    );
    golden(
        &format!("{prefix}(get-info :reason-unknown)(check-sat)"),
        &["--competition=incremental"],
        "producer",
        "success\nsuccess\nsuccess\nsuccess\nunknown\n(error \"command failed\")\n",
        false,
    );
}

#[path = "support/checked_boolean_equality.rs"]
mod checked_boolean_equality;

#[test]
fn checked_boolean_equalities_and_adjudicated_splits_reach_public_answers() {
    for &(_, script, expected) in checked_boolean_equality::CASES {
        let script = script
            .split("(get-model")
            .next()
            .unwrap()
            .split("(get-value")
            .next()
            .unwrap();
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", &format!("{expected}\n"), true);
        }
        #[cfg(feature = "proofs")]
        for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
            golden(script, args, "", &format!("{expected}\n"), true);
        }
    }
}

#[test]
fn checked_adjudicated_incremental_split_preserves_every_answer() {
    for &(_, script, expected) in checked_boolean_equality::INCREMENTAL_CASES {
        let stdout = expected
            .iter()
            .map(|status| format!("{status}\n"))
            .collect::<String>();
        for args in [&[][..], &["--competition"][..]] {
            golden(script, args, "", &stdout, true);
        }
        #[cfg(feature = "proofs")]
        for args in [&["--proofs"][..], &["--competition", "--proofs"][..]] {
            golden(script, args, "", &stdout, true);
        }
    }
}
