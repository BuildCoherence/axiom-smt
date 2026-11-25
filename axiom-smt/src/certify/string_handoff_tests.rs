//! The finalizer seam over the independent string evaluator: the
//! accepted handle alone holds the model; a veto names the first false
//! original and carries no part of the candidate; the evaluator's own
//! refusal, stop, and incompletion pass through unchanged; and a
//! corrected next check is accepted by a fresh call.

use crate::certify::string_eval::{
    StrIncompleteReason, StrKind, StrNode, StrPayload, StrRefusalReason, StrSort, StrValue,
    WorkBudget,
};
use crate::certify::string_handoff::{
    certify_strings, FalseOriginal, StringCertification, StringPublicationRefusal,
};
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};

/// A publication stand-in: it can publish a string model only through
/// an accepted handle, and it records everything it publishes.
#[derive(Default)]
struct MockFinalizer {
    published: Vec<Vec<Option<StrValue>>>,
    vetoes: usize,
    refusals: usize,
    stops: usize,
    incompletes: usize,
}

impl MockFinalizer {
    fn decide(&mut self, cert: StringCertification) {
        match cert {
            StringCertification::Accepted(handle) => {
                // The publication goes through the handle: the whole
                // artifact is authorized, then copied out.
                let artifact = handle.model();
                handle
                    .authorize(artifact)
                    .expect("the whole artifact is authorized");
                self.published.push(artifact.to_vec());
            }
            StringCertification::Veto { .. } => self.vetoes += 1,
            StringCertification::Refused { .. } => self.refusals += 1,
            StringCertification::Stopped(..) => self.stops += 1,
            StringCertification::Incomplete { .. } => self.incompletes += 1,
        }
    }
}

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn unb() -> WorkBudget {
    WorkBudget::unbounded()
}

/// A word built from code points known to be in the alphabet.
fn word(pts: &[u32]) -> crate::certify::strings::Word {
    crate::certify::strings::Word::from(pts)
}

fn sw(pts: &[u32]) -> Option<StrValue> {
    Some(StrValue::Word(word(pts)))
}

fn z(v: i64) -> ExactInteger {
    ExactInteger::from(v)
}

/// A check control whose cancellation token is already set.
fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    token.cancel();
    control
}

/// The one-assertion table of `(= (str.len s) k)`.
fn len_eq(k: i64) -> Vec<StrNode> {
    vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(k))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ]
}

#[test]
fn a_valid_candidate_is_accepted_and_only_the_handle_holds_the_model() {
    let table = len_eq(2);
    let model = vec![sw(&[0x61, 0x62]), None, None, None];
    let cert = certify_strings(&table, model, &[3], &[], &live(), unb());
    match cert {
        StringCertification::Accepted(handle) => {
            assert_eq!(handle.model(), &[sw(&[0x61, 0x62]), None, None, None]);
        }
        other => panic!("expected the accepted handle, got {other:?}"),
    }
}

#[test]
fn a_veto_carries_no_part_of_the_model() {
    let table = len_eq(3);
    let model = vec![sw(&[0x61, 0x62]), None, None, None];
    let cert = certify_strings(&table, model, &[3], &[], &live(), unb());
    let cert = match cert {
        StringCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assertion {
                    position: 0,
                    node: 3
                }
            );
            cert
        }
        other => panic!("expected a veto, got {other:?}"),
    };
    // The model's word must not appear anywhere in the decision.
    let rendered = format!("{cert:?}");
    assert!(!rendered.contains("0x61"));
    assert!(!rendered.contains("Word"));
}

#[test]
fn a_false_assumption_vetoes_naming_the_assumption() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(2))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(false)),
    ];
    let model = vec![sw(&[0x61, 0x62]), None, None, None, None];
    let cert = certify_strings(&table, model, &[3], &[4], &live(), unb());
    match cert {
        StringCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assumption {
                    position: 0,
                    node: 4
                }
            );
        }
        other => panic!("expected a veto, got {other:?}"),
    }
}

#[test]
fn a_to_int_case_asserted_with_the_wrong_value_vetoes() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrToInt, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(8))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![sw(&[0x37]), None, None, None];
    let cert = certify_strings(&table, model, &[3], &[], &live(), unb());
    match cert {
        StringCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assertion {
                    position: 0,
                    node: 3
                }
            );
        }
        other => panic!("expected a veto, got {other:?}"),
    }
}

#[test]
fn a_to_int_case_asserted_with_the_right_value_is_accepted() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrToInt, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(8))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![sw(&[0x38]), None, None, None];
    let cert = certify_strings(&table, model, &[3], &[], &live(), unb());
    match cert {
        StringCertification::Accepted(handle) => {
            assert_eq!(handle.model(), &[sw(&[0x38]), None, None, None]);
        }
        other => panic!("expected the accepted handle, got {other:?}"),
    }
}

#[test]
fn a_failed_membership_vetoes() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![0, 1]),
    ];
    let model = vec![sw(&[0x62]), None, None];
    let cert = certify_strings(&table, model, &[2], &[], &live(), unb());
    match cert {
        StringCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assertion {
                    position: 0,
                    node: 2
                }
            );
        }
        other => panic!("expected a veto, got {other:?}"),
    }
}

#[test]
fn a_membership_held_by_the_model_is_accepted() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![0, 1]),
    ];
    let model = vec![sw(&[0x61]), None, None];
    let cert = certify_strings(&table, model, &[2], &[], &live(), unb());
    match cert {
        StringCertification::Accepted(handle) => {
            assert_eq!(handle.model(), &[sw(&[0x61]), None, None]);
        }
        other => panic!("expected the accepted handle, got {other:?}"),
    }
}

#[test]
fn the_corrected_next_check_succeeds_and_nothing_was_published_in_between() {
    let mut finalizer = MockFinalizer::default();
    let table = len_eq(3);
    let model = vec![sw(&[0x61, 0x62]), None, None, None];
    finalizer.decide(certify_strings(&table, model, &[3], &[], &live(), unb()));
    assert_eq!(finalizer.published.len(), 0);
    assert_eq!(finalizer.vetoes, 1);

    let model = vec![sw(&[0x61, 0x62, 0x63]), None, None, None];
    finalizer.decide(certify_strings(&table, model, &[3], &[], &live(), unb()));
    assert_eq!(finalizer.vetoes, 1);
    assert_eq!(finalizer.published.len(), 1);
    assert_eq!(
        finalizer.published[0],
        vec![sw(&[0x61, 0x62, 0x63]), None, None, None]
    );
}

#[test]
fn the_handle_authorizes_only_the_whole_artifact() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::constant(StrSort::Int),
        StrNode::constant(StrSort::Bool),
        StrNode::constant(StrSort::String),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ];
    let model = vec![
        sw(&[0x61]),
        Some(StrValue::Int(z(7))),
        bz(true),
        sw(&[0x62]),
        None,
    ];
    let handle = match certify_strings(&table, model, &[4], &[], &live(), unb()) {
        StringCertification::Accepted(handle) => handle,
        other => panic!("expected the accepted handle, got {other:?}"),
    };
    let whole = handle.model();
    handle
        .authorize(whole)
        .expect("the whole artifact is authorized");
    // Every proper prefix shares the address but shortens the length.
    for end in 0..whole.len() {
        assert_eq!(
            handle.authorize(&whole[..end]),
            Err(StringPublicationRefusal::WrongModel)
        );
    }
    // Every proper suffix shortens from the front.
    for start in 1..whole.len() {
        assert_eq!(
            handle.authorize(&whole[start..]),
            Err(StringPublicationRefusal::WrongModel)
        );
    }
}

fn bz(v: bool) -> Option<StrValue> {
    Some(StrValue::Bool(v))
}

#[test]
fn a_model_copied_elsewhere_is_refused() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ];
    let model = vec![sw(&[0x61, 0x62]), None];
    let handle = match certify_strings(&table, model, &[1], &[], &live(), unb()) {
        StringCertification::Accepted(handle) => handle,
        other => panic!("expected the accepted handle, got {other:?}"),
    };
    // Same contents, a different allocation: the handle certifies its
    // own artifact, by address and length, never by equality.
    let copy = handle.model().to_vec();
    assert_eq!(
        handle.authorize(&copy),
        Err(StringPublicationRefusal::WrongModel)
    );
}

#[test]
fn an_evaluator_refusal_passes_through_unchanged() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![2]),
    ];
    let model = vec![sw(&[0x61]), None];
    let cert = certify_strings(&table, model, &[], &[], &live(), unb());
    match cert {
        StringCertification::Refused { node, reason } => {
            assert_eq!(node, 1);
            assert_eq!(reason, StrRefusalReason::OperandOutOfTable);
        }
        other => panic!("expected the evaluator's refusal, got {other:?}"),
    }
}

#[test]
fn an_evaluator_stop_passes_through_unchanged() {
    let table = len_eq(2);
    let model = vec![sw(&[0x61, 0x62]), None, None, None];
    let cert = certify_strings(&table, model, &[3], &[], &stopped(), unb());
    match cert {
        StringCertification::Stopped(reason) => {
            assert_eq!(reason, StopReason::Cancelled);
        }
        other => panic!("expected the evaluator's stop, got {other:?}"),
    }
}

#[test]
fn an_evaluator_incompletion_passes_through_unchanged() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x64])),
        ),
        StrNode::op(StrKind::StrReplaceRe, StrSort::String, vec![0, 1, 2]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ];
    let model = vec![sw(&[0x61, 0x62, 0x63]), None, None, None, None];
    let cert = certify_strings(&table, model, &[4], &[], &live(), unb());
    match cert {
        StringCertification::Incomplete { node, reason } => {
            assert_eq!(node, 3);
            assert_eq!(
                reason,
                StrIncompleteReason::NotBuilt {
                    operation: crate::certify::string_eval::NotBuiltOperation::ReplaceRe
                }
            );
        }
        other => panic!("expected the evaluator's incompletion, got {other:?}"),
    }
}

#[test]
fn a_veto_from_the_second_assertion_names_the_position() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(2))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(3))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 4]),
    ];
    let model = vec![sw(&[0x61, 0x62]), None, None, None, None, None];
    let cert = certify_strings(&table, model, &[3, 5], &[], &live(), unb());
    match cert {
        StringCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assertion {
                    position: 1,
                    node: 5
                }
            );
        }
        other => panic!("expected a veto, got {other:?}"),
    }
}

#[test]
fn a_model_with_a_slot_past_the_table_is_never_accepted() {
    // The extra slot names no constant; its out-of-alphabet word must
    // never reach an accepted handle.
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    let model = vec![None, Some(StrValue::Word(word(&[0x3_0000])))];
    let cert = certify_strings(&table, model, &[0], &[], &live(), unb());
    assert!(
        matches!(cert, StringCertification::Refused { node: 1, .. }),
        "{cert:?}"
    );
}
