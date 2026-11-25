//! The independent string evaluator: the structural refusals, each
//! naming the node or the constant; the order rule, assertions before
//! assumptions, by position; and the standard's reading of n-ary `=`
//! and `distinct`.

use crate::certify::string_eval::{
    evaluate, StrKind, StrNode, StrPayload, StrRefusalReason, StrSort, StrValue, WorkBudget,
};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};

pub(super) fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(super) fn unb() -> WorkBudget {
    WorkBudget::unbounded()
}

/// A word built from code points known to be in the alphabet.
pub(super) fn word(pts: &[u32]) -> Word {
    Word::from(pts)
}

/// A model entry: the word value of one constant.
pub(super) fn sw(pts: &[u32]) -> Option<StrValue> {
    Some(StrValue::Word(word(pts)))
}

/// An exact integer from an i64 literal.
pub(super) fn z(v: i64) -> ExactInteger {
    ExactInteger::from(v)
}

pub(super) fn iz(v: i64) -> Option<StrValue> {
    Some(StrValue::Int(z(v)))
}

pub(super) fn bz(v: bool) -> Option<StrValue> {
    Some(StrValue::Bool(v))
}

/// A check control whose cancellation token is already set.
pub(super) fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    token.cancel();
    control
}

/// The one-assertion table of `(= (str.len s) k)` over the string
/// constant `s`, the model word, and the asserted length.
pub(super) fn len_eq(table_word: &[u32], k: i64) -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(k))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    (table, vec![sw(table_word), None, None, None])
}

// --- the structural refusals, one per reason --------------------------------

#[test]
fn an_operand_at_the_tables_length_is_refused() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![2]),
    ];
    let model = vec![sw(&[0x61, 0x62]), None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::OperandOutOfTable
        }
    );
}

#[test]
fn a_forward_operand_is_refused() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![1]),
    ];
    let model = vec![sw(&[0x61]), None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::ForwardOperand
        }
    );
}

#[test]
fn an_operand_not_a_language_constructor_is_refused() {
    // A conditional language: an `ite` of sort RegLan is not a
    // constructor node, and `str.in_re` refuses to take it.
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::op(StrKind::ReNone, StrSort::RegLan, vec![]),
        StrNode::op(StrKind::ReAll, StrSort::RegLan, vec![]),
        StrNode::op(StrKind::Ite, StrSort::RegLan, vec![0, 1, 2]),
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![4, 3]),
    ];
    let model = vec![None, None, None, None, sw(&[0x61]), None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 5,
            reason: StrRefusalReason::OperandNotConstructor
        }
    );
}

#[test]
fn an_operator_with_the_wrong_operand_count_is_refused() {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::op(StrKind::Not, StrSort::Bool, vec![0, 0]),
    ];
    let model = vec![None, None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::OperandCount
        }
    );
}

#[test]
fn an_equality_with_one_operand_is_refused() {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![0]),
    ];
    let model = vec![None, None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::OperandCount
        }
    );
}

#[test]
fn an_operand_of_the_wrong_sort_is_refused() {
    let table = vec![
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(3))),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
    ];
    let model = vec![None, None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::OperandSort
        }
    );
}

#[test]
fn a_node_declaring_the_wrong_result_sort_is_refused() {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::op(StrKind::Not, StrSort::Int, vec![0]),
    ];
    let model = vec![None, None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::ResultSortMismatch
        }
    );
}

#[test]
fn a_boolean_literal_without_a_payload_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::none(),
    )];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::PayloadMissing
        }
    );
}

#[test]
fn a_boolean_literal_with_an_integer_payload_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Int(z(1)),
    )];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::PayloadWrongKind
        }
    );
}

#[test]
fn a_literal_word_above_the_alphabet_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::WordLit,
        StrSort::String,
        StrPayload::Word(word(&[0x30_0000])),
    )];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::PayloadOutOfAlphabet
        }
    );
}

#[test]
fn a_range_with_a_multi_letter_endpoint_is_the_kernels_empty_language() {
    // The membership kernel takes any two words; an endpoint of more
    // than one code point makes the language empty.
    let table = vec![
        StrNode::op_with_payload(
            StrKind::ReRange,
            StrSort::RegLan,
            vec![],
            StrPayload::ReRange(word(&[0x61, 0x62]), word(&[0x61])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![1, 0]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(false)),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![2, 3]),
    ];
    let model: Vec<Option<StrValue>> = (0..5).map(|_| None).collect();
    assert_eq!(
        evaluate(&table, &model, &[4], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_constant_without_a_model_value_is_refused() {
    let table = vec![StrNode::constant(StrSort::String)];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::ModelValueMissing
        }
    );
}

#[test]
fn a_string_constant_given_an_integer_is_refused() {
    let table = vec![StrNode::constant(StrSort::String)];
    let model = vec![iz(3)];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::ModelValueSortMismatch
        }
    );
}

#[test]
fn a_boolean_constant_given_a_string_is_refused() {
    let table = vec![StrNode::constant(StrSort::Bool)];
    let model = vec![sw(&[0x61])];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::ModelValueSortMismatch
        }
    );
}

#[test]
fn a_model_word_above_the_alphabet_is_refused() {
    let table = vec![StrNode::constant(StrSort::String)];
    let model = vec![sw(&[0x30_0000])];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::ModelValueOutOfAlphabet
        }
    );
}

#[test]
fn a_model_value_on_a_non_constant_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    let model = vec![bz(true)];
    assert_eq!(
        evaluate(&table, &model, &[], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::ModelValueOnNonConstant
        }
    );
}

#[test]
fn a_root_at_the_tables_length_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[1], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 1,
            reason: StrRefusalReason::RootOutOfTable
        }
    );
}

#[test]
fn a_non_boolean_root_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::IntLit,
        StrSort::Int,
        StrPayload::Int(z(3)),
    )];
    let model = vec![None];
    assert_eq!(
        evaluate(&table, &model, &[0], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Refused {
            node: 0,
            reason: StrRefusalReason::RootNotBoolean
        }
    );
}

// --- the standard's reading of the core --------------------------------------

#[test]
fn an_n_ary_equality_of_three_words_is_decided() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x78])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x78])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x79])),
        ),
        // (x x y): the third operand breaks the equality.
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![0, 1, 2]),
        StrNode::op(StrKind::Not, StrSort::Bool, vec![3]),
        // (x x x): every operand equals the first.
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![0, 1, 0]),
        StrNode::op(StrKind::And, StrSort::Bool, vec![4, 5]),
    ];
    let model: Vec<Option<StrValue>> = (0..7).map(|_| None).collect();
    assert_eq!(
        evaluate(&table, &model, &[6], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_four_operand_distinct_is_decided_by_the_standard() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x63])),
        ),
        // (a b a c): two operands are equal, so not distinct.
        StrNode::op(StrKind::Distinct, StrSort::Bool, vec![0, 1, 2, 3]),
        StrNode::op(StrKind::Not, StrSort::Bool, vec![4]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x64])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x65])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x66])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x67])),
        ),
        // (d e f g): no two are equal.
        StrNode::op(StrKind::Distinct, StrSort::Bool, vec![6, 7, 8, 9]),
        StrNode::op(StrKind::And, StrSort::Bool, vec![5, 10]),
    ];
    let model: Vec<Option<StrValue>> = (0..11).map(|_| None).collect();
    assert_eq!(
        evaluate(&table, &model, &[11], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn ite_selects_the_branch_the_model_makes_true() {
    let table = vec![
        StrNode::constant(StrSort::Bool),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::op(StrKind::Ite, StrSort::String, vec![0, 1, 2]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![3, 4]),
    ];
    let model = vec![bz(false), None, None, None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[5], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

// --- the three rejections the bead names, and their valid twins --------------

#[test]
fn a_model_with_the_wrong_length_is_the_first_false_assertion() {
    let (table, model) = len_eq(&[0x61, 0x62], 3);
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 0 }
    );
}

#[test]
fn a_model_with_the_right_length_is_valid() {
    let (table, model) = len_eq(&[0x61, 0x62, 0x63], 3);
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_to_int_case_asserted_with_the_wrong_value_is_false() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrToInt, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(8))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![sw(&[0x37]), None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 0 }
    );
}

#[test]
fn a_to_int_case_asserted_with_the_right_value_is_valid() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrToInt, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(8))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![sw(&[0x38]), None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_from_int_case_asserted_with_the_wrong_word_is_false() {
    let table = vec![
        StrNode::constant(StrSort::Int),
        StrNode::op(StrKind::StrFromInt, StrSort::String, vec![0]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x33])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![iz(4), None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 0 }
    );
}

#[test]
fn a_from_int_case_asserted_with_the_right_word_is_valid() {
    let table = vec![
        StrNode::constant(StrSort::Int),
        StrNode::op(StrKind::StrFromInt, StrSort::String, vec![0]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x33])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
    ];
    let model = vec![iz(3), None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_failed_membership_is_false() {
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
    assert_eq!(
        evaluate(&table, &model, &[2], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 0 }
    );
}

#[test]
fn a_membership_held_by_the_model_is_valid() {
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
    assert_eq!(
        evaluate(&table, &model, &[2], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

// --- the order rule -----------------------------------------------------------

#[test]
fn a_false_assumption_is_reported_when_every_assertion_is_true() {
    let (table, mut model) = len_eq(&[0x61, 0x62], 2);
    model.push(None);
    let table = {
        let mut t = table;
        t.push(StrNode::literal(
            StrKind::BoolLit,
            StrSort::Bool,
            StrPayload::Bool(false),
        ));
        t
    };
    assert_eq!(
        evaluate(&table, &model, &[3], &[4], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssumption { position: 0 }
    );
}

#[test]
fn assertions_are_reported_before_assumptions() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(2))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(3))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 4]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(false)),
    ];
    let model = vec![sw(&[0x61, 0x62]), None, None, None, None, None, None];
    // Assertion 1 is false, and the assumption is false too; the
    // assertion is the first false original.
    assert_eq!(
        evaluate(&table, &model, &[3, 5], &[6], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 1 }
    );
}

#[test]
fn the_first_false_assertion_in_list_order_is_reported() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrLen, StrSort::Int, vec![0]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(2))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 2]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(3))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 4]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(4))),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![1, 6]),
    ];
    let model = vec![sw(&[0x61, 0x62]), None, None, None, None, None, None, None];
    // Assertions 1 and 2 are both false; the first in list order wins.
    assert_eq!(
        evaluate(&table, &model, &[3, 5, 7], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::FalseAssertion { position: 1 }
    );
}
