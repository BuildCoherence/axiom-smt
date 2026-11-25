use super::*;

const STRINGS: [&str; 3] = ["QF_S", "QF_SLIA", "QF_SNIA"];

#[cfg(feature = "certify")]
fn limits() -> CheckLimits {
    CheckLimits {
        timeout: Some(std::time::Duration::from_secs(2)),
        ..CheckLimits::default()
    }
}

#[cfg(feature = "certify")]
#[test]
fn string_cores_replay_named_assertions_and_preserve_quoted_spelling() {
    for logic in STRINGS {
        let source = format!(
            "(set-logic {logic})(declare-fun x () String)\
            (assert (! (= x \"a\") :named a))\
            (assert (! (str.in_re x (str.to_re \"b\")) :named |other word|))\
            (assert (! true :named spare))(check-sat)(get-unsat-core)"
        );
        let out = core_replies(&source, &limits());
        assert_eq!(
            out[out.len() - 2],
            Some(Reply::Status(CheckStatus::Unsat)),
            "{logic}: {out:?}"
        );
        assert_eq!(
            out.last(),
            Some(&core(&["a", "|other word|"])),
            "{logic}: {out:?}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn string_cores_keep_background_and_allow_empty_names() {
    for (assertions, expected) in [
        ("(assert false)(assert (! true :named spare))", core(&[])),
        (
            "(declare-fun x () String)(assert (= x \"a\"))\
          (assert (! (str.in_re x (str.to_re \"b\")) :named conflict))(assert (! true :named spare))",
            core(&["conflict"]),
        ),
    ] {
        let out = core_replies(
            &format!("(set-logic QF_SLIA){assertions}(check-sat)(get-unsat-core)"),
            &limits(),
        );
        assert_eq!(
            out[out.len() - 2],
            Some(Reply::Status(CheckStatus::Unsat)),
            "{out:?}"
        );
        assert_eq!(out.last(), Some(&expected), "{out:?}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn string_cores_refuse_annotations_aliases_and_decoded_name_collisions() {
    for body in [
        "(assert (! false :named a))(assert (! true :named |a|))",
        "(assert (! false :named 1))",
        "(assert (! false :named a :named b))",
        "(assert (! false :other a))",
        "(assert (and (! false :named nested) true))",
        "(define-fun hidden () Bool (! false :named hidden-name))(assert false)",
        "(declare-fun a () String)(assert (! false :named a))",
        "(assert (! false :named a))(declare-fun |a| () String)",
        "(assert (! false :named a))(assert a)",
        "(assert (! false :named |a|))(assert |a|)",
        "(define-fun alias () Bool later)(assert (! false :named later))",
        "(assert (|!| false :named a))",
    ] {
        let out = core_replies(
            &format!("(set-logic QF_S){body}(check-sat)(get-unsat-core)"),
            &limits(),
        );
        assert!(
            !out.iter().any(|r| matches!(
                r,
                Some(Reply::Status(CheckStatus::Sat | CheckStatus::Unsat)) | Some(Reply::Core(_))
            )),
            "{body}: {out:?}"
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn string_cores_require_the_current_checked_query() {
    for mutation in [
        "(assert true)",
        "(declare-fun fresh () String)",
        "(define-fun fresh () String \"x\")",
        "(push 1)",
        "(pop 1)",
        "(check-sat-assuming ())",
        "(reset-assertions)",
        "(reset)",
    ] {
        let out = core_replies(
            &format!(
                "(set-logic QF_S)(assert (! false :named a))\
            (check-sat)(get-unsat-core){mutation}(get-unsat-core)"
            ),
            &limits(),
        );
        assert!(
            out.iter().any(|r| matches!(r, Some(Reply::Core(_)))),
            "{out:?}"
        );
        assert!(
            !matches!(out.last(), Some(Some(Reply::Core(_)))),
            "{mutation}: {out:?}"
        );
    }
    for body in [
        "(assert (! true :named a))",
        "(assert (! (forall ((x String)) (= x x)) :named a))",
    ] {
        let out = core_replies(
            &format!("(set-logic QF_S){body}(check-sat)(get-unsat-core)"),
            &limits(),
        );
        assert!(!matches!(out.last(), Some(Some(Reply::Core(_)))), "{out:?}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn string_cores_fall_back_to_the_original_names_when_replay_stops() {
    let out = core_replies(
        "(set-logic QF_S)(assert (! false :named a))\
        (assert (! true :named spare))(check-sat)(get-unsat-core)",
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        },
    );
    assert_eq!(out.last(), Some(&core(&["a", "spare"])), "{out:?}");
}

#[test]
fn string_names_do_not_change_option_off_behavior() {
    for logic in STRINGS {
        let out = replies(
            &format!("(set-logic {logic})(assert (! false :named a))(check-sat)(get-unsat-core)"),
            ProofMode::Disabled,
        );
        assert!(
            out.iter()
                .any(|r| matches!(r, Some(Reply::Status(CheckStatus::Unknown(_))))),
            "{out:?}"
        );
        assert!(
            !out.iter().any(|r| matches!(r, Some(Reply::Core(_)))),
            "{out:?}"
        );
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_library_calls_cannot_open_a_strings_core_driver() {
    let out = core_replies(
        "(set-logic QF_S)(assert (! false :named a))(check-sat)(get-unsat-core)",
        &CheckLimits::default(),
    );
    assert!(!out.iter().any(|r| matches!(r, Some(Reply::Core(_)))));
    assert!(out
        .iter()
        .any(|r| matches!(r, Some(Reply::Status(CheckStatus::Unknown(_))))));
}
