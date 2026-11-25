use super::*;
use crate::reader::{FormReader, ReadOutcome};

fn routed(source: &str, cores: bool) -> Vec<Option<Reply>> {
    let mut reader = FormReader::new("integer-rewrite-route");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut route = None;
    let mut start = true;
    let limits = CheckLimits::default();
    let mut replies = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = serve_with_core_limits(
            &mut route,
            form,
            start,
            ProofMode::Disabled,
            &limits,
            None,
            cores.then_some(&limits),
        );
        if let Some(open) = &route {
            assert_eq!(open.state.cores, cores);
            assert_eq!(open.state.rewrite.is_none(), cores);
            if let Some(session) = &open.state.rewrite {
                assert!(!session.disabled());
            }
        }
        if reply == Some(Reply::Success) {
            start = false;
        }
        replies.push(reply);
    }
    replies
}

fn statuses(replies: Vec<Option<Reply>>) -> Vec<CheckStatus> {
    replies
        .into_iter()
        .filter_map(|reply| match reply {
            Some(Reply::Status(status)) => Some(status),
            _ => None,
        })
        .collect()
}

#[test]
fn rewritten_unsat_is_confined_to_the_live_pushed_assertions() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let source = format!(
            "(set-logic {logic})(declare-const b Bool)\
             (assert (= (ite b 1 2) 1))\
             (push 1)(assert (= (ite b 1 2) 2))(check-sat)\
             (pop 1)(check-sat)"
        );
        assert_eq!(
            statuses(routed(&source, false)),
            [CheckStatus::Unsat, CheckStatus::Sat],
            "{logic}"
        );
    }
}

#[test]
fn reset_assertions_removes_rewritten_unsat_before_a_fresh_check() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let source = format!(
            "(set-logic {logic})(declare-const b Bool)\
             (assert (= (ite b 1 2) 1))(assert (= (ite b 1 2) 2))(check-sat)\
             (reset-assertions)(check-sat)\
             (declare-const b Bool)(assert (= (ite b 1 2) 2))(check-sat)\
             (assert b)(check-sat)"
        );
        assert_eq!(
            statuses(routed(&source, false)),
            [
                CheckStatus::Unsat,
                CheckStatus::Sat,
                CheckStatus::Sat,
                CheckStatus::Unsat,
            ],
            "{logic}"
        );
    }
}

#[test]
fn core_enabled_integer_routes_never_create_a_rewrite_session() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let source = format!(
            "(set-logic {logic})(declare-const b Bool)\
             (assert (= (ite b 1 2) 1))(check-sat)\
             (push 1)(assert (not b))(check-sat)(pop 1)\
             (reset-assertions)(check-sat)"
        );
        let replies = routed(&source, true);
        assert_eq!(replies[0], Some(Reply::Success));
        assert_eq!(statuses(replies).len(), 3);
    }
}

#[test]
fn refused_assumptions_preserve_the_live_rewritten_contradiction() {
    for logic in ["QF_LIA", "QF_IDL"] {
        let source = format!(
            "(set-logic {logic})(declare-const b Bool)\
             (assert (= (ite b 1 2) 1))(assert (= (ite b 1 2) 2))\
             (check-sat)(check-sat-assuming (b))(check-sat)"
        );
        let replies = routed(&source, false);
        assert!(matches!(&replies[5], Some(Reply::Refused(message))
        if message == &format!(
            "check-sat-assuming is not available for {logic}: this logic answers status only"
        )));
        assert_eq!(
            statuses(replies),
            [CheckStatus::Unsat, CheckStatus::Unsat],
            "{logic}"
        );
    }
}
