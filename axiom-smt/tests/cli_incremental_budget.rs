#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;

use support::transcript;

#[test]
fn scaled_incremental_checks_stop_without_ending_the_stream() {
    for logic in [
        "LIA",
        "QF_LIA",
        "QF_NIA",
        "QF_ALIA",
        "QF_AUFLIA",
        "QF_ANIA",
        "QF_UFNIA",
        "BV",
    ] {
        let result = transcript(
            &format!("(set-logic {logic})(assert true)(check-sat)(push 1)(assert false)(check-sat)(pop 1)(check-sat)(exit)"),
            &["--competition=incremental", "--incremental-time-scale=4294967295"],
        );
        assert!(result.status.success(), "{logic}: {result:?}");
        assert!(result.stderr.is_empty(), "{logic}: {result:?}");
        assert_eq!(result.stdout, b"unknown\nunknown\nunknown\n", "{logic}");
    }
}

#[test]
fn exempt_incremental_logics_keep_answers_at_the_scaled_cap() {
    for logic in ["QF_BV", "QF_LRA"] {
        let result = transcript(
            &format!("(set-logic {logic})(assert true)(check-sat)(push 1)(assert false)(check-sat)(pop 1)(check-sat)(exit)"),
            &["--competition=incremental", "--incremental-time-scale=4294967295"],
        );
        assert!(result.status.success(), "{logic}: {result:?}");
        assert!(result.stderr.is_empty(), "{logic}: {result:?}");
        assert_eq!(result.stdout, b"sat\nunsat\nsat\n", "{logic}");
    }
}

#[test]
fn default_profiles_and_scaled_measurement_keep_simple_answers() {
    let mut profiles: Vec<&[&str]> = vec![
        &[],
        &["--competition"],
        &["--competition=single-query"],
        &["--competition=incremental"],
        &["--competition=model-validation"],
        &["--competition=parallel"],
        &["--competition=incremental", "--incremental-time-scale=10"],
    ];
    if cfg!(feature = "certify") {
        profiles.push(&["--competition=unsat-core"]);
    }
    for args in profiles {
        let result = transcript("(set-logic QF_UF)(assert true)(check-sat)", args);
        assert!(result.status.success(), "{args:?}: {result:?}");
        assert!(result.stderr.is_empty(), "{args:?}: {result:?}");
        assert_eq!(result.stdout, b"sat\n", "{args:?}");
    }
}

#[test]
fn measurement_scale_rejects_invalid_or_other_profile_invocations() {
    for args in [
        vec!["--competition=incremental", "--incremental-time-scale=0"],
        vec!["--competition=incremental", "--incremental-time-scale=bad"],
        vec![
            "--competition=incremental",
            "--incremental-time-scale=10",
            "--incremental-time-scale=10",
        ],
        vec!["--competition=single-query", "--incremental-time-scale=10"],
        vec![
            "--competition=model-validation",
            "--incremental-time-scale=10",
        ],
        vec!["--competition=parallel", "--incremental-time-scale=10"],
        vec!["--competition", "--incremental-time-scale=10"],
    ] {
        let result = transcript("(set-logic QF_UF)(assert true)(check-sat)", &args);
        assert!(!result.status.success(), "{args:?}: {result:?}");
        assert!(result.stdout.is_empty(), "{args:?}: {result:?}");
        assert!(result.stderr.is_empty(), "{args:?}: {result:?}");
    }
}

#[test]
fn explicit_total_and_measurement_scale_keep_stream_continuation() {
    for total in ["1", "1200000", "3600000"] {
        let result = transcript(
            "(set-logic QF_LIA)(assert true)(check-sat)(push 1)(assert false)(check-sat)(pop 1)(check-sat)(exit)",
            &["--competition=incremental", &format!("--competition-time-limit-ms={total}"), "--incremental-time-scale=4294967295"],
        );
        assert!(result.status.success(), "{result:?}");
        assert!(result.stderr.is_empty(), "{result:?}");
        assert_eq!(result.stdout, b"unknown\nunknown\nunknown\n");
    }
}

#[test]
fn invalid_total_overrides_fail_before_input() {
    for args in [
        vec!["--competition=incremental", "--competition-time-limit-ms=0"],
        vec![
            "--competition=incremental",
            "--competition-time-limit-ms=bad",
        ],
        vec![
            "--competition=incremental",
            "--competition-time-limit-ms=1",
            "--competition-time-limit-ms=1",
        ],
        vec![
            "--competition=single-query",
            "--competition-time-limit-ms=1",
        ],
    ] {
        let result = transcript("(set-logic QF_UF)(assert true)(check-sat)", &args);
        assert!(!result.status.success(), "{result:?}");
        assert!(result.stdout.is_empty(), "{result:?}");
        assert!(result.stderr.is_empty(), "{result:?}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn core_track_uses_the_total_override_for_checked_preparation() {
    let result = transcript(
        "(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic QF_UF)(assert (! false :named bad))(check-sat)(get-unsat-core)",
        &["--competition=unsat-core", "--competition-time-limit-ms=10000"],
    );
    assert!(result.status.success(), "{result:?}");
    assert!(result.stderr.is_empty(), "{result:?}");
    assert_eq!(result.stdout, b"unsat\n(bad)\n");
}
