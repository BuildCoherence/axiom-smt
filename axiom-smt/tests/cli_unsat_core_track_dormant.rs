#![cfg(not(feature = "certify"))]

#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;
use support::transcript;

const SCRIPT: &str = "(set-option :print-success false)(set-option :produce-unsat-cores true)\
    (set-logic QF_UF)(declare-fun p () Bool)(assert (! p :named a))(assert (! (not p) :named b))\
    (check-sat)(get-unsat-core)(exit)";

#[test]
fn shipped_cli_refuses_the_unsat_core_track_before_input() {
    for args in [
        vec!["--competition=unsat-core"],
        vec!["--competition=unsat-core", "--stats"],
    ] {
        let result = transcript(SCRIPT, &args);
        assert!(!result.status.success(), "{args:?}: {result:?}");
        assert!(
            result.stdout.is_empty() && result.stderr.is_empty(),
            "{args:?}: {result:?}"
        );
    }
    let result = transcript(SCRIPT, &["--competition"]);
    assert!(!result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"unsupported\n");
    assert!(result.stderr.is_empty(), "{result:?}");
}

#[test]
fn a_build_without_checked_cores_keeps_the_core_option_and_command_unsupported() {
    let result = transcript(
        "(set-option :produce-unsat-cores true)(get-option :produce-unsat-cores)\
         (set-logic QF_UF)(declare-fun p () Bool)(assert (! p :named a))\
         (assert (! (not p) :named b))(check-sat)(get-unsat-core)",
        &[],
    );
    assert_eq!(
        String::from_utf8_lossy(&result.stdout),
        "unsupported\nunsupported\nunsat\nunsupported\n"
    );
    assert!(!result.status.success(), "{result:?}");
}
