use axiom_native_consumer::compiler::compile;
use axiom_native_consumer::replay::{run, Mode};
use axiom_native_consumer::trace::Trace;
use axiom_smt::query::{ProofMode, SessionConfig};
use axiom_smt::session::CheckStatus;

fn fixture(name: &str) -> (&'static [u8], &'static str) {
    match name {
        "sat" => (
            include_bytes!("fixtures/sat_shape.smt2"),
            include_str!("fixtures/sat_shape.capture.tsv"),
        ),
        "unsat" => (
            include_bytes!("fixtures/unsat_shape.smt2"),
            include_str!("fixtures/unsat_shape.capture.tsv"),
        ),
        "scopes" => (
            include_bytes!("fixtures/scopes.smt2"),
            include_str!("fixtures/scopes.capture.tsv"),
        ),
        "let" => (
            include_bytes!("fixtures/let_origin.smt2"),
            include_str!("fixtures/let_origin.capture.tsv"),
        ),
        "value" => (
            include_bytes!("fixtures/value_shape.smt2"),
            include_str!("fixtures/value_shape.capture.tsv"),
        ),
        "timeout" => (
            include_bytes!("fixtures/timeout.smt2"),
            include_str!("fixtures/timeout.capture.tsv"),
        ),
        "empty" => (
            include_bytes!("fixtures/empty_check.smt2"),
            include_str!("fixtures/empty_check.capture.tsv"),
        ),
        _ => panic!("unknown fixture"),
    }
}

#[test]
fn empty_preparation_charges_capture_and_verification_to_check_phase() {
    let (trace, length) = fixture_trace("empty");
    let (checks, costs) = run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Prepare,
        &[],
    )
    .unwrap();
    assert_eq!(checks.len(), 1);
    assert!(checks[0].status.is_none());
    assert!(checks[0].assertions.is_empty());
    assert_eq!(costs.construction_ns, 0);
    assert!(costs.check_artifacts_ns > 0);
}

fn fixture_trace(name: &str) -> (Trace, usize) {
    let (source, capture) = fixture(name);
    (compile(source.to_vec(), capture).unwrap(), source.len())
}

fn config(proof_mode: ProofMode) -> SessionConfig {
    SessionConfig {
        proof_mode,
        ..SessionConfig::default()
    }
}

#[test]
fn prepare_observes_actual_native_snapshots_without_solving() {
    for name in ["sat", "unsat", "scopes", "let", "value", "timeout"] {
        let (trace, length) = fixture_trace(name);
        let (checks, costs) = run(
            &trace,
            length,
            config(ProofMode::Disabled),
            Mode::Prepare,
            &[],
        )
        .unwrap();
        assert_eq!(checks.len(), trace.checks);
        assert!(checks
            .iter()
            .all(|check| check.status.is_none() && check.mutation_epoch.is_some()));
        assert!(costs.check_artifacts_ns > 0);
        assert!(costs.construction_ns > 0);
    }
    let (trace, length) = fixture_trace("timeout");
    let (checks, _) = run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Prepare,
        &[],
    )
    .unwrap();
    assert_eq!(checks[0].timeout_ms, Some(25));
}

#[test]
fn sat_unsat_scopes_and_expanded_definitions_solve() {
    let (sat, sat_length) = fixture_trace("sat");
    let (unsat, unsat_length) = fixture_trace("unsat");
    let (scopes, scopes_length) = fixture_trace("scopes");
    let (sat_result, sat_costs) = run(
        &sat,
        sat_length,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[],
    )
    .unwrap();
    let (unsat_result, _) = run(
        &unsat,
        unsat_length,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[],
    )
    .unwrap();
    let (scope_results, _) = run(
        &scopes,
        scopes_length,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[],
    )
    .unwrap();
    assert_eq!(sat_result[0].status, Some(CheckStatus::Sat));
    assert_eq!(unsat_result[0].status, Some(CheckStatus::Unsat));
    assert_eq!(
        scope_results
            .iter()
            .map(|check| check.status)
            .collect::<Vec<_>>(),
        vec![
            Some(CheckStatus::Sat),
            Some(CheckStatus::Sat),
            Some(CheckStatus::Unsat),
            Some(CheckStatus::Sat),
            Some(CheckStatus::Sat)
        ]
    );
    assert_eq!(scope_results[2].assumptions.len(), 3);
    assert_eq!(
        scope_results[2].assumptions[0],
        scope_results[2].assumptions[1]
    );
    assert!(scope_results[2].assumptions[2].2);
    assert!(sat_costs.check_artifacts_ns > 0);
}

#[test]
fn native_model_observations_match_real_cli_fixture_values() {
    let (trace, length) = fixture_trace("value");
    let (checks, _) = run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[1, 3],
    )
    .unwrap();
    assert_eq!(checks[0].status, Some(CheckStatus::Sat));
    assert_eq!(
        checks[0].values,
        vec![(1, "true".into()), (3, "false".into())]
    );
}

#[test]
fn malformed_or_stale_trace_never_produces_a_check() {
    {
        let (mut tampered, length) = fixture_trace("scopes");
        tampered.operations.swap(2, 3);
        assert!(run(
            &tampered,
            length,
            config(ProofMode::Disabled),
            Mode::Solve,
            &[]
        )
        .is_err());
    }
    let (mut trace, length) = fixture_trace("scopes");
    let check = trace
        .operations
        .iter_mut()
        .find(|op| op.kind == "check-sat")
        .unwrap();
    check.native_after += 1;
    assert!(run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Prepare,
        &[]
    )
    .is_err());
    let (trace, length) = fixture_trace("sat");
    assert!(run(
        &trace,
        length / 2,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[]
    )
    .is_err());
}

#[test]
fn pre_capture_stop_has_real_unknown_reason_and_next_check_recovers() {
    let (mut trace, length) = fixture_trace("scopes");
    let first = trace
        .operations
        .iter_mut()
        .find(|op| op.kind == "check-sat")
        .unwrap();
    first.data = first.data.replace(",-:", ",0:");
    trace.validate(length).unwrap();
    let (checks, _) = run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Solve,
        &[],
    )
    .unwrap();
    assert!(matches!(checks[0].status, Some(CheckStatus::Unknown(_))));
    assert_eq!(checks[0].mutation_epoch, None);
    assert!(checks[0].stop_reason.is_some());
    assert_eq!(checks[1].status, Some(CheckStatus::Sat));
    assert!(run(
        &trace,
        length,
        config(ProofMode::Disabled),
        Mode::Prepare,
        &[]
    )
    .is_err());
}

#[cfg(not(feature = "proofs"))]
#[test]
fn enabled_proofs_are_visibly_unavailable_when_compiled_out() {
    let (trace, length) = fixture_trace("unsat");
    let error = run(&trace, length, config(ProofMode::Enabled), Mode::Solve, &[]).unwrap_err();
    assert!(error.contains("ProofsUnavailable"));
}

#[cfg(feature = "proofs")]
#[test]
fn compiled_in_disabled_and_enabled_proofs_both_check_original_unsat() {
    let (trace, length) = fixture_trace("unsat");
    for mode in [ProofMode::Disabled, ProofMode::Enabled] {
        let (checks, _) = run(&trace, length, config(mode), Mode::Solve, &[]).unwrap();
        assert_eq!(checks[0].proof_mode, mode);
        assert_eq!(checks[0].status, Some(CheckStatus::Unsat));
    }
}
