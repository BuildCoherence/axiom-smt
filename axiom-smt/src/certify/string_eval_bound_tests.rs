//! The independent string evaluator's bounds: the work budget counting
//! work, not nodes, with a charge exactly at the bound and one just
//! inside; the cooperative stop, before any verdict; the index bounds;
//! the two not-built operators, typed; and language equality, decided
//! only where the structure decides it.

use crate::certify::string_eval::{
    evaluate, StrEvalResult, StrIncompleteReason, StrKind, StrNode, StrPayload, StrRefusalReason,
    StrSort, StrValue, WorkBudget,
};
use crate::certify::string_eval_tests::{len_eq, live, stopped, sw, unb, word, z};
use crate::check_control::StopReason;

// --- the budget counts work, not nodes ----------------------------------------

fn concat_table() -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let a = word(&vec![0x61; 100]);
    let b = word(&vec![0x62; 100]);
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrConcat, StrSort::String, vec![0, 1]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ];
    let model = vec![Some(StrValue::Word(a)), Some(StrValue::Word(b)), None, None];
    (table, model)
}

#[test]
fn replacement_amplification_respects_the_word_length_bound() {
    for rounds in [20, 21] {
        let mut table = vec![
            StrNode::literal(
                StrKind::WordLit,
                StrSort::String,
                StrPayload::Word(word(&[97])),
            ),
            StrNode::literal(
                StrKind::WordLit,
                StrSort::String,
                StrPayload::Word(word(&[97, 97])),
            ),
        ];
        let mut previous = 0;
        for _ in 0..rounds {
            table.push(StrNode::op(
                StrKind::StrReplaceAll,
                StrSort::String,
                vec![previous, 0, 1],
            ));
            previous = (table.len() - 1) as u32;
        }
        table.push(StrNode::literal(
            StrKind::BoolLit,
            StrSort::Bool,
            StrPayload::Bool(true),
        ));
        let model = vec![None; table.len()];
        let result = evaluate(
            &table,
            &model,
            &[(table.len() - 1) as u32],
            &[],
            &live(),
            WorkBudget::new(1 << 40),
        );
        if rounds == 20 {
            assert_eq!(result, StrEvalResult::Valid);
        } else {
            assert_eq!(
                result,
                StrEvalResult::Incomplete {
                    node: 22,
                    reason: StrIncompleteReason::WordLength { bound: 1 << 20 },
                }
            );
        }
    }
}

#[test]
fn concatenation_respects_the_word_length_bound() {
    for extra in [0, 1] {
        let (table, mut model) = concat_table();
        model[0] = sw(&vec![97; 1 << 19]);
        model[1] = sw(&vec![98; (1 << 19) + extra]);
        let result = evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1 << 40));
        if extra == 0 {
            assert_eq!(result, StrEvalResult::Valid);
        } else {
            assert_eq!(
                result,
                StrEvalResult::Incomplete {
                    node: 2,
                    reason: StrIncompleteReason::WordLength { bound: 1 << 20 },
                }
            );
        }
    }
}

#[test]
fn the_budget_counts_work_not_nodes() {
    let (table, model) = concat_table();
    // Four nodes would cost sixteen flat units; the model words cost
    // two hundred, and the concatenation of two hundred-letter words
    // charges the work.
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(300)),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 2,
            reason: StrIncompleteReason::WorkBound { bound: 300 }
        }
    );
    // The full charge: the model words (200), the constants (8), the
    // concatenation (804), the literal (4).
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1016)),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_budget_below_the_model_word_lengths_is_exhausted_before_any_node() {
    let (table, model) = concat_table();
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(5)),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 0,
            reason: StrIncompleteReason::WorkBound { bound: 5 }
        }
    );
}

#[test]
fn a_budget_exactly_at_the_total_charge_allows_the_verdict() {
    let (table, model) = concat_table();
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1016)),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_budget_one_below_the_total_charge_is_exhausted() {
    let (table, model) = concat_table();
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1015)),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::WorkBound { bound: 1015 }
        }
    );
}

fn membership_table() -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::ReStar, StrSort::RegLan, vec![1]),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![0, 2]),
    ];
    let word20 = word(&[0x61; 20]);
    let model = vec![Some(StrValue::Word(word20)), None, None, None];
    (table, model)
}

#[test]
fn a_membership_work_charge_ends_in_the_typed_incomplete() {
    let (table, model) = membership_table();
    // The charge of the membership node: 64 + the kernel's bound over
    // the 21 positions of the twenty-letter word, one word per row and
    // 168 units per relation allocated: the literal 168 + 21 * 2 = 210,
    // the star 168 + 21 * 3 + 21 * 21 + 21 = 693. Whole-word metadata adds 154 units: 20 + 4 + 8 + 4 + 967 + 154.
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1_157)),
        crate::certify::string_eval::StrEvalResult::Valid
    );
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), WorkBudget::new(1_156)),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::WorkBound { bound: 1_156 }
        }
    );
}

#[test]
fn a_membership_whose_work_bound_overflows_is_the_typed_incomplete() {
    // Twelve million positions: the closure's row unions alone, the rows
    // times the relation words, pass the largest count.
    let (table, mut model) = membership_table();
    model[0] = Some(StrValue::Word(word(&vec![0x61; 12_000_000])));
    assert!(matches!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::WorkBound { .. }
        }
    ));
}

// --- the stop -----------------------------------------------------------------

#[test]
fn a_cancelled_control_stops_before_any_verdict() {
    let (table, model) = len_eq(&[0x61, 0x62], 2);
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &stopped(), unb()),
        crate::certify::string_eval::StrEvalResult::Stopped(StopReason::Cancelled)
    );
}

// --- the index bounds ----------------------------------------------------------

#[test]
fn str_at_at_the_first_and_last_index_and_one_past() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(0))),
        StrNode::op(StrKind::StrAt, StrSort::String, vec![0, 1]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![2, 3]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(1))),
        StrNode::op(StrKind::StrAt, StrSort::String, vec![0, 5]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![6, 7]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(2))),
        StrNode::op(StrKind::StrAt, StrSort::String, vec![0, 9]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![10, 11]),
        StrNode::op(StrKind::And, StrSort::Bool, vec![4, 8, 12]),
    ];
    let model = vec![
        sw(&[0x61, 0x62]),
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
    ];
    assert_eq!(
        evaluate(&table, &model, &[13], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_substr_of_zero_and_of_the_full_length_is_decided() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(0))),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(0))),
        StrNode::op(StrKind::StrSubstr, StrSort::String, vec![0, 1, 2]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![3, 4]),
        StrNode::literal(StrKind::IntLit, StrSort::Int, StrPayload::Int(z(3))),
        StrNode::op(StrKind::StrSubstr, StrSort::String, vec![0, 1, 6]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(word(&[0x61, 0x62, 0x63])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![7, 8]),
        StrNode::op(StrKind::And, StrSort::Bool, vec![5, 9]),
    ];
    let model = vec![
        sw(&[0x61, 0x62, 0x63]),
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
    ];
    assert_eq!(
        evaluate(&table, &model, &[10], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

// --- the not-built operators ---------------------------------------------------

fn replace_re_table(kind: StrKind) -> Vec<StrNode> {
    vec![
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
        StrNode::op(kind, StrSort::String, vec![0, 1, 2]),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ]
}

#[test]
fn replace_re_is_not_built_and_never_guessed() {
    let table = replace_re_table(StrKind::StrReplaceRe);
    let model = vec![sw(&[0x61, 0x62, 0x63]), None, None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[4], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::NotBuilt {
                operation: crate::certify::string_eval::NotBuiltOperation::ReplaceRe
            }
        }
    );
}

#[test]
fn replace_re_all_is_not_built_and_never_guessed() {
    let table = replace_re_table(StrKind::StrReplaceReAll);
    let model = vec![sw(&[0x61, 0x62, 0x63]), None, None, None, None];
    assert_eq!(
        evaluate(&table, &model, &[4], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::NotBuilt {
                operation: crate::certify::string_eval::NotBuiltOperation::ReplaceReAll
            }
        }
    );
}

// --- language equality ----------------------------------------------------------

#[test]
fn language_equality_is_structural_equality_of_the_constructors() {
    let table = vec![
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![0, 1]),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x62])),
        ),
        StrNode::op(StrKind::Equal, StrSort::Bool, vec![0, 3]),
        StrNode::op(StrKind::Not, StrSort::Bool, vec![4]),
        StrNode::op(StrKind::And, StrSort::Bool, vec![2, 5]),
    ];
    let model: Vec<Option<StrValue>> = (0..7).map(|_| None).collect();
    assert_eq!(
        evaluate(&table, &model, &[6], &[], &live(), unb()),
        crate::certify::string_eval::StrEvalResult::Valid
    );
}

#[test]
fn a_language_equality_the_structure_does_not_decide_is_named() {
    let table = vec![
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op(StrKind::ReStar, StrSort::RegLan, vec![0]),
        StrNode::op(StrKind::ReStar, StrSort::RegLan, vec![1]),
        StrNode::op(StrKind::Distinct, StrSort::Bool, vec![1, 2]),
    ];
    let model: Vec<Option<StrValue>> = (0..4).map(|_| None).collect();
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        StrEvalResult::Incomplete {
            node: 3,
            reason: StrIncompleteReason::LanguageEquality
        }
    );
}

#[test]
fn a_model_longer_than_the_table_is_named() {
    let (table, mut model) = len_eq(&[0x61], 1);
    model.push(None);
    assert_eq!(
        evaluate(&table, &model, &[3], &[], &live(), unb()),
        StrEvalResult::Refused {
            node: 4,
            reason: StrRefusalReason::ModelLength
        }
    );
}

#[test]
fn a_long_counted_membership_uses_verified_evidence() {
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::op_with_payload(
            StrKind::ReToRe,
            StrSort::RegLan,
            vec![],
            StrPayload::Word(word(&[0x61])),
        ),
        StrNode::op_with_payload(
            StrKind::RePow,
            StrSort::RegLan,
            vec![1],
            StrPayload::RePow(5000.into()),
        ),
        StrNode::op(StrKind::StrInRe, StrSort::Bool, vec![0, 2]),
    ];
    let model = vec![
        Some(StrValue::Word(word(&vec![0x61; 5000]))),
        None,
        None,
        None,
    ];
    assert_eq!(
        evaluate(
            &table,
            &model,
            &[3],
            &[],
            &live(),
            WorkBudget::new(10_000_000)
        ),
        StrEvalResult::Valid
    );
    let wrong = vec![
        Some(StrValue::Word(word(&vec![0x62; 5000]))),
        None,
        None,
        None,
    ];
    assert!(!matches!(
        evaluate(
            &table,
            &wrong,
            &[3],
            &[],
            &live(),
            WorkBudget::new(10_000_000)
        ),
        StrEvalResult::Valid
    ));
    let mut negated = table;
    negated.push(StrNode::op(StrKind::Not, StrSort::Bool, vec![3]));
    let mut wrong_negated = wrong;
    wrong_negated.push(None);
    assert!(matches!(
        evaluate(
            &negated,
            &wrong_negated,
            &[4],
            &[],
            &live(),
            WorkBudget::new(10_000_000)
        ),
        StrEvalResult::Incomplete { .. }
    ));
}
