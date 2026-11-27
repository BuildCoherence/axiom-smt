//! The evaluator's guards against a wrong accept and against unbounded
//! work: language equality never decided by structure alone, a shared
//! language structure charged and walked per node under the stop
//! control, a model refused unless it matches the table slot for slot,
//! and every charge an upper bound checked before its work.

use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use crate::certify::string_eval::{
    evaluate, StrEvalResult, StrKind, StrNode, StrPayload, StrRefusalReason, StrSort, StrValue,
    WorkBudget,
};
use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn none_model(n: usize) -> Vec<Option<StrValue>> {
    vec![None; n]
}

fn sw(pts: &[u32]) -> Option<StrValue> {
    Some(StrValue::Word(Word::from(pts)))
}

fn to_re(pts: &[u32]) -> StrNode {
    StrNode::op_with_payload(
        StrKind::ReToRe,
        StrSort::RegLan,
        vec![],
        StrPayload::Word(Word::from(pts)),
    )
}

fn re(kind: StrKind, args: Vec<u32>) -> StrNode {
    StrNode::op(kind, StrSort::RegLan, args)
}

fn boolean(kind: StrKind, args: Vec<u32>) -> StrNode {
    StrNode::op(kind, StrSort::Bool, args)
}

#[test]
fn unexpanded_regular_language_constant_is_refused() {
    let table = vec![
        StrNode::constant(StrSort::RegLan),
        boolean(StrKind::Equal, vec![0, 0]),
    ];
    for value in [None, Some(StrValue::RegLan(0))] {
        assert_eq!(
            evaluate(
                &table,
                &[value, None],
                &[1],
                &[],
                &live(),
                WorkBudget::unbounded(),
            ),
            StrEvalResult::Refused {
                node: 0,
                reason: StrRefusalReason::RegLanConstant,
            }
        );
    }
}

/// `(str.to_re "a")` and `links` chained `(re.++ x x)` nodes, each over
/// the node before it, then `(= top top)`.
fn concat_chain(links: usize) -> Vec<StrNode> {
    let mut table = vec![to_re(&[0x61])];
    for k in 0..links {
        table.push(re(StrKind::ReConcat, vec![k as u32, k as u32]));
    }
    let top = links as u32;
    table.push(boolean(StrKind::Equal, vec![top, top]));
    table
}

/// A control that times out after `polls` polls.
fn stop_after(polls: usize) -> CheckControl {
    let seen = Rc::new(Cell::new(0usize));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..Default::default()
        },
        move || {
            seen.set(seen.get() + 1);
            if seen.get() <= polls {
                Duration::ZERO
            } else {
                Duration::from_secs(10)
            }
        },
    )
}

// --- language equality ---------------------------------------------------------

#[test]
fn distinct_languages_of_different_structure_are_never_valid() {
    // `a*` and `(a*)*` denote one language: the assertion is false in
    // every model.
    let table = vec![
        to_re(&[0x61]),
        re(StrKind::ReStar, vec![0]),
        re(StrKind::ReStar, vec![1]),
        boolean(StrKind::Distinct, vec![1, 2]),
    ];
    let result = evaluate(
        &table,
        &none_model(4),
        &[3],
        &[],
        &live(),
        WorkBudget::unbounded(),
    );
    assert!(
        matches!(result, StrEvalResult::Incomplete { node: 3, .. }),
        "{result:?}"
    );
}

#[test]
fn an_equality_of_one_language_in_two_structures_is_never_false() {
    // `(not (= a* (a*)*))`: false in every model.
    let table = vec![
        to_re(&[0x61]),
        re(StrKind::ReStar, vec![0]),
        re(StrKind::ReStar, vec![1]),
        boolean(StrKind::Equal, vec![1, 2]),
        boolean(StrKind::Not, vec![3]),
    ];
    let result = evaluate(
        &table,
        &none_model(5),
        &[4],
        &[],
        &live(),
        WorkBudget::unbounded(),
    );
    assert!(
        matches!(result, StrEvalResult::Incomplete { node: 3, .. }),
        "{result:?}"
    );
}

#[test]
fn a_decided_pair_settles_an_equality_beside_an_undecided_one() {
    // `(= "a" "b" a*)` is false by its first pair; `(distinct a* a* "b")`
    // is false by its first pair; neither waits on the undecided pair.
    let table = vec![
        to_re(&[0x61]),
        to_re(&[0x62]),
        re(StrKind::ReStar, vec![0]),
        boolean(StrKind::Equal, vec![0, 1, 2]),
        boolean(StrKind::Not, vec![3]),
        boolean(StrKind::Distinct, vec![2, 2, 1]),
        boolean(StrKind::Not, vec![5]),
    ];
    let result = evaluate(
        &table,
        &none_model(7),
        &[4, 6],
        &[],
        &live(),
        WorkBudget::unbounded(),
    );
    assert_eq!(result, StrEvalResult::Valid);
}

#[test]
fn an_ite_over_languages_is_compared_by_the_chosen_branch() {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(false)),
        to_re(&[0x61]),
        to_re(&[0x62]),
        StrNode::op(StrKind::Ite, StrSort::RegLan, vec![0, 1, 2]),
        boolean(StrKind::Equal, vec![3, 2]),
    ];
    let result = evaluate(
        &table,
        &none_model(5),
        &[4],
        &[],
        &live(),
        WorkBudget::unbounded(),
    );
    assert_eq!(result, StrEvalResult::Valid);
}

#[test]
fn an_ite_over_languages_is_refused_as_a_membership_operand() {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        to_re(&[0x61]),
        to_re(&[0x62]),
        StrNode::op(StrKind::Ite, StrSort::RegLan, vec![0, 1, 2]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::from(&[0x61][..])),
        ),
        boolean(StrKind::StrInRe, vec![4, 3]),
    ];
    let result = evaluate(
        &table,
        &none_model(6),
        &[5],
        &[],
        &live(),
        WorkBudget::unbounded(),
    );
    assert!(
        matches!(result, StrEvalResult::Refused { node: 5, .. }),
        "{result:?}"
    );
}

// --- the shared language structure -----------------------------------------------

#[test]
fn a_shared_language_chain_is_charged_per_node() {
    // Twenty links: 21 distinct nodes, 2^21 - 1 along the tree.
    let table = concat_chain(20);
    let root = table.len() as u32 - 1;
    let model = none_model(table.len());
    let result = evaluate(
        &table,
        &model,
        &[root],
        &[],
        &live(),
        WorkBudget::new(10_000),
    );
    assert_eq!(result, StrEvalResult::Valid);
}

#[test]
fn sixty_four_chained_concats_finish_within_a_small_budget() {
    let table = concat_chain(64);
    let root = table.len() as u32 - 1;
    let model = none_model(table.len());
    let result = evaluate(
        &table,
        &model,
        &[root],
        &[],
        &live(),
        WorkBudget::new(100_000),
    );
    assert_eq!(result, StrEvalResult::Valid);
}

#[test]
fn a_stop_during_the_language_count_is_stopped() {
    // One poll per node in table order passes; the next poll is the
    // first node of the equality's language count.
    let table = concat_chain(8);
    let root = table.len() as u32 - 1;
    let model = none_model(table.len());
    let control = stop_after(table.len());
    let result = evaluate(
        &table,
        &model,
        &[root],
        &[],
        &control,
        WorkBudget::unbounded(),
    );
    assert_eq!(result, StrEvalResult::Stopped(StopReason::TimedOut));
}

#[test]
fn a_stop_anywhere_in_a_membership_is_stopped() {
    // Every poll up to the verdict observes the stop, the membership
    // charge's walk over the language included: a stop after any number
    // of polls is Stopped until enough pass for the verdict.
    let table = vec![
        StrNode::constant(StrSort::String),
        to_re(&[0x61]),
        re(StrKind::ReStar, vec![1]),
        boolean(StrKind::StrInRe, vec![0, 2]),
    ];
    let mut model = none_model(table.len());
    model[0] = sw(&[0x61; 20]);
    let mut stopped = 0;
    let decided = (0..1000).find(|&polls| {
        let control = stop_after(polls);
        match evaluate(&table, &model, &[3], &[], &control, WorkBudget::unbounded()) {
            StrEvalResult::Stopped(StopReason::TimedOut) => {
                stopped += 1;
                false
            }
            StrEvalResult::Valid => true,
            other => panic!("after {polls} polls: {other:?}"),
        }
    });
    assert_eq!(decided, Some(stopped));
}

// --- the model's shape -------------------------------------------------------------

#[test]
fn a_model_longer_than_the_table_is_refused() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    let model = vec![None, Some(StrValue::Word(Word::from(&[0x3_0000][..])))];
    let result = evaluate(&table, &model, &[0], &[], &live(), WorkBudget::unbounded());
    assert!(
        matches!(result, StrEvalResult::Refused { node: 1, .. }),
        "{result:?}"
    );
}

// --- every charge before its work ----------------------------------------------------

/// Twenty one-letter constants, their `str.++`, and its equality with
/// the twenty-letter literal. Charges: the model words 20, the
/// constants 80, the concatenation 4 + 4 * 20 * 5 rounds = 404, the
/// literal 4, the equality 4 + 4 * 20 = 84: 592 in all.
fn twenty_operand_concat() -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let mut table: Vec<StrNode> = (0..20)
        .map(|_| StrNode::constant(StrSort::String))
        .collect();
    table.push(StrNode::op(
        StrKind::StrConcat,
        StrSort::String,
        (0..20).collect(),
    ));
    table.push(StrNode::literal(
        StrKind::WordLit,
        StrSort::String,
        StrPayload::Word(Word::from(&[0x61; 20][..])),
    ));
    table.push(boolean(StrKind::Equal, vec![20, 21]));
    let mut model: Vec<Option<StrValue>> = (0..20).map(|_| sw(&[0x61])).collect();
    model.extend([None, None, None]);
    (table, model)
}

#[test]
fn an_n_ary_concat_is_charged_per_round_before_it_runs() {
    let (table, model) = twenty_operand_concat();
    let result = evaluate(&table, &model, &[22], &[], &live(), WorkBudget::new(400));
    assert!(
        matches!(result, StrEvalResult::Incomplete { node: 20, .. }),
        "{result:?}"
    );
}

#[test]
fn an_n_ary_concat_at_its_full_charge_is_decided() {
    let (table, model) = twenty_operand_concat();
    let at = evaluate(&table, &model, &[22], &[], &live(), WorkBudget::new(592));
    assert_eq!(at, StrEvalResult::Valid);
    let below = evaluate(&table, &model, &[22], &[], &live(), WorkBudget::new(591));
    assert!(
        matches!(below, StrEvalResult::Incomplete { node: 22, .. }),
        "{below:?}"
    );
}

/// `(not (str.is_digit (ite true x y)))` with a hundred-letter `x`.
/// Charges: the model words 101, the literal and the constants 12, the
/// ite 8 + 4 * 100 = 408, the digit test 4, the negation 2: 527 in all.
fn ite_copy() -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::constant(StrSort::String),
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::Ite, StrSort::String, vec![0, 1, 2]),
        boolean(StrKind::StrIsDigit, vec![3]),
        boolean(StrKind::Not, vec![4]),
    ];
    let model = vec![None, sw(&[0x61; 100]), sw(&[0x62]), None, None, None];
    (table, model)
}

#[test]
fn an_ite_charges_the_copy_of_the_chosen_value() {
    let (table, model) = ite_copy();
    let result = evaluate(&table, &model, &[5], &[], &live(), WorkBudget::new(300));
    assert!(
        matches!(result, StrEvalResult::Incomplete { node: 3, .. }),
        "{result:?}"
    );
    let at = evaluate(&table, &model, &[5], &[], &live(), WorkBudget::new(527));
    assert_eq!(at, StrEvalResult::Valid);
    let below = evaluate(&table, &model, &[5], &[], &live(), WorkBudget::new(526));
    assert!(
        matches!(below, StrEvalResult::Incomplete { node: 5, .. }),
        "{below:?}"
    );
}

/// `distinct` over two hundred empty words: no letter to compare, and
/// 19,900 pairs. Charges: the constants 800, the distinct 4 + 19,900 =
/// 19,904: 20,704 in all.
fn empty_word_distinct() -> (Vec<StrNode>, Vec<Option<StrValue>>) {
    let mut table: Vec<StrNode> = (0..200)
        .map(|_| StrNode::constant(StrSort::String))
        .collect();
    table.push(boolean(StrKind::Distinct, (0..200).collect()));
    let mut model: Vec<Option<StrValue>> = (0..200).map(|_| sw(&[])).collect();
    model.push(None);
    (table, model)
}

#[test]
fn a_many_operand_distinct_is_charged_per_pair_before_it_runs() {
    let (table, model) = empty_word_distinct();
    let result = evaluate(
        &table,
        &model,
        &[200],
        &[],
        &live(),
        WorkBudget::new(10_000),
    );
    assert!(
        matches!(result, StrEvalResult::Incomplete { node: 200, .. }),
        "{result:?}"
    );
    let at = evaluate(
        &table,
        &model,
        &[200],
        &[],
        &live(),
        WorkBudget::new(20_704),
    );
    assert_eq!(at, StrEvalResult::FalseAssertion { position: 0 });
    let below = evaluate(
        &table,
        &model,
        &[200],
        &[],
        &live(),
        WorkBudget::new(20_703),
    );
    assert!(
        matches!(below, StrEvalResult::Incomplete { node: 200, .. }),
        "{below:?}"
    );
}

fn seval5_exhausted(result: StrEvalResult, node: u32, bound: usize) {
    assert_eq!(
        result,
        StrEvalResult::Incomplete {
            node,
            reason: crate::certify::string_eval::StrIncompleteReason::WorkBound { bound },
        }
    );
}

#[test]
fn empty_concat_operand_walk_is_budgeted() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        StrNode::op(StrKind::StrConcat, StrSort::String, vec![0; 4096]),
    ];
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[],
            &[],
            &stop_after(table.len()),
            WorkBudget::new(100),
        ),
        1,
        100,
    );

    let odd = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        StrNode::op(StrKind::StrConcat, StrSort::String, vec![0; 33]),
    ];
    seval5_exhausted(
        evaluate(&odd, &[], &[], &[], &live(), WorkBudget::new(200)),
        1,
        200,
    );
    let mut args = vec![0; 33];
    args[0] = 1;
    let mixed = vec![
        odd[0].clone(),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::from(&[0x61][..])),
        ),
        StrNode::op(StrKind::StrConcat, StrSort::String, args),
    ];
    seval5_exhausted(
        evaluate(&mixed, &[], &[], &[], &live(), WorkBudget::new(280)),
        2,
        280,
    );
}

#[test]
fn empty_word_equality_pairs_are_budgeted() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        boolean(StrKind::Equal, vec![0; 4096]),
    ];
    seval5_exhausted(
        evaluate(&table, &[], &[1], &[], &live(), WorkBudget::new(100)),
        1,
        100,
    );
}

#[test]
fn word_literal_copy_is_budgeted() {
    let table = vec![StrNode::literal(
        StrKind::WordLit,
        StrSort::String,
        StrPayload::Word(Word::from(&[0x61; 4096][..])),
    )];
    seval5_exhausted(
        evaluate(&table, &[], &[], &[], &live(), WorkBudget::new(4098)),
        0,
        4098,
    );
}

fn seval5_big_integer() -> crate::exact::ExactInteger {
    crate::exact::ExactInteger::parse(&"9".repeat(4096)).unwrap()
}

#[test]
fn big_integer_literal_copy_is_budgeted() {
    let table = vec![StrNode::literal(
        StrKind::IntLit,
        StrSort::Int,
        StrPayload::Int(seval5_big_integer()),
    )];
    seval5_exhausted(
        evaluate(&table, &[], &[], &[], &live(), WorkBudget::new(4)),
        0,
        4,
    );
}

#[test]
fn big_integer_model_copy_is_budgeted() {
    let table = vec![StrNode::constant(StrSort::Int)];
    let model = vec![Some(StrValue::Int(seval5_big_integer()))];
    seval5_exhausted(
        evaluate(&table, &model, &[], &[], &live(), WorkBudget::new(4)),
        0,
        4,
    );
}

#[test]
fn large_integer_arithmetic_uses_storage_upper_bound() {
    let table = vec![
        StrNode::constant(StrSort::Int),
        StrNode::op(StrKind::IntNeg, StrSort::Int, vec![0]),
    ];
    let model = vec![Some(StrValue::Int(seval5_big_integer()))];
    seval5_exhausted(
        evaluate(&table, &model, &[], &[], &live(), WorkBudget::new(40960)),
        1,
        40960,
    );
}

#[test]
fn empty_source_replace_charges_replacement() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        StrNode::constant(StrSort::String),
        StrNode::op(StrKind::StrReplace, StrSort::String, vec![0, 0, 1]),
    ];
    let model = vec![None, sw(&[0x61; 4096])];
    seval5_exhausted(
        evaluate(&table, &model, &[], &[], &live(), WorkBudget::new(4200)),
        2,
        4200,
    );
}

#[test]
fn repeated_assertion_roots_are_budgeted() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &vec![0; 4096],
            &[],
            &live(),
            WorkBudget::new(4),
        ),
        0,
        4,
    );
}

#[test]
fn repeated_assumption_roots_are_budgeted() {
    let table = vec![StrNode::literal(
        StrKind::BoolLit,
        StrSort::Bool,
        StrPayload::Bool(true),
    )];
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[],
            &vec![0; 4096],
            &live(),
            WorkBudget::new(4),
        ),
        0,
        4,
    );
}

#[test]
fn table_and_model_state_are_reserved_before_allocation_and_scan() {
    let table =
        vec![StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)); 1000];
    seval5_exhausted(
        evaluate(
            &table,
            &none_model(1000),
            &[999],
            &[],
            &live(),
            WorkBudget::new(4),
        ),
        0,
        4,
    );
}

#[test]
fn language_reach_is_refused_before_its_first_poll() {
    let table = concat_chain(8);
    let root = table.len() as u32 - 1;
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[root],
            &[],
            &stop_after(table.len()),
            WorkBudget::new(44),
        ),
        root,
        44,
    );

    let leaf = vec![
        re(StrKind::ReNone, vec![]),
        boolean(StrKind::Equal, vec![0, 0]),
    ];
    seval5_exhausted(
        evaluate(&leaf, &[], &[1], &[], &live(), WorkBudget::new(18)),
        1,
        18,
    );
}

#[test]
fn language_reach_charges_edges_before_enumerating_them() {
    let table = vec![
        re(StrKind::ReNone, vec![]),
        re(StrKind::ReUnion, vec![0; 4096]),
        boolean(StrKind::Equal, vec![1, 1]),
    ];
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[2],
            &[],
            &stop_after(table.len()),
            WorkBudget::new(100),
        ),
        2,
        100,
    );

    seval5_exhausted(
        evaluate(&table, &[], &[2], &[], &live(), WorkBudget::new(5000)),
        2,
        5000,
    );
}

#[test]
fn language_equality_charges_payload_comparisons() {
    let table = vec![
        to_re(&[0x61; 4096]),
        to_re(&[0x61; 4096]),
        boolean(StrKind::Equal, vec![0, 1]),
    ];
    seval5_exhausted(
        evaluate(&table, &[], &[2], &[], &live(), WorkBudget::new(33000)),
        2,
        33000,
    );
}

#[test]
fn distinct_language_pairs_charge_payload_work() {
    let mut table = vec![to_re(&[0x61; 4096]), to_re(&[0x61; 4096])];
    table.push(boolean(StrKind::Distinct, (0..32).map(|i| i % 2).collect()));
    seval5_exhausted(
        evaluate(&table, &[], &[2], &[], &live(), WorkBudget::new(40000)),
        2,
        40000,
    );
}

#[test]
fn membership_setup_is_refused_before_its_first_poll() {
    let mut table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        re(StrKind::ReAll, vec![]),
        boolean(StrKind::StrInRe, vec![0, 1]),
    ];
    table.extend(
        (0..1000)
            .map(|_| StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true))),
    );
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[2],
            &[],
            &stop_after(3),
            WorkBudget::new(1100),
        ),
        2,
        1100,
    );
}

#[test]
fn membership_setup_charges_unreachable_word_payloads() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        re(StrKind::ReAll, vec![]),
        boolean(StrKind::StrInRe, vec![0, 1]),
        to_re(&[0x61; 4096]),
    ];
    seval5_exhausted(
        evaluate(
            &table,
            &[],
            &[2],
            &[],
            &stop_after(6),
            WorkBudget::new(1000),
        ),
        2,
        1000,
    );
}

#[test]
fn membership_setup_charges_unreachable_integer_payloads() {
    let table = vec![
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        re(StrKind::ReAll, vec![]),
        boolean(StrKind::StrInRe, vec![0, 1]),
        StrNode::op_with_payload(
            StrKind::RePow,
            StrSort::RegLan,
            vec![1],
            StrPayload::RePow(seval5_big_integer()),
        ),
    ];
    seval5_exhausted(
        evaluate(&table, &[], &[2], &[], &live(), WorkBudget::new(1000)),
        2,
        1000,
    );
}

#[test]
fn membership_walks_charge_an_unreachable_constructor_prefix() {
    let mut table = vec![StrNode::literal(
        StrKind::WordLit,
        StrSort::String,
        StrPayload::Word(Word::empty()),
    )];
    table.extend((0..1000).map(|_| re(StrKind::ReNone, vec![])));
    table.push(re(StrKind::ReAll, vec![]));
    table.push(boolean(StrKind::StrInRe, vec![0, 1001]));
    seval5_exhausted(
        evaluate(&table, &[], &[1002], &[], &live(), WorkBudget::new(20000)),
        1002,
        20000,
    );
}

#[test]
fn language_equality_charges_node_pairs() {
    let table = concat_chain(8);
    seval5_exhausted(
        evaluate(&table, &[], &[9], &[], &live(), WorkBudget::new(800)),
        9,
        800,
    );
}

#[test]
fn membership_setup_charges_constructor_edges() {
    let table = vec![
        re(StrKind::ReNone, vec![]),
        re(StrKind::ReUnion, vec![0; 1000]),
        StrNode::literal(
            StrKind::WordLit,
            StrSort::String,
            StrPayload::Word(Word::empty()),
        ),
        boolean(StrKind::StrInRe, vec![2, 1]),
    ];
    seval5_exhausted(
        evaluate(&table, &[], &[3], &[], &live(), WorkBudget::new(10000)),
        3,
        10000,
    );
}

#[test]
fn distinct_word_costing_charges_the_operand_summary() {
    let mut args = vec![0; 200];
    args[0] = 1;
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::constant(StrSort::String),
        boolean(StrKind::Distinct, args),
    ];
    let model = vec![sw(&[]), sw(&[0x61]), None];
    seval5_exhausted(
        evaluate(
            &table,
            &model,
            &[2],
            &[],
            &stop_after(3),
            WorkBudget::new(20000),
        ),
        2,
        20000,
    );
    seval5_exhausted(
        evaluate(&table, &model, &[2], &[], &live(), WorkBudget::new(20211)),
        2,
        20211,
    );
    assert_eq!(
        evaluate(&table, &model, &[2], &[], &live(), WorkBudget::new(20212)),
        StrEvalResult::FalseAssertion { position: 0 },
    );
}

#[test]
fn distinct_word_costing_accounts_for_the_prepaid_slot() {
    let mut args = vec![0; 200];
    args[0] = 1;
    args[1] = 1;
    let table = vec![
        StrNode::constant(StrSort::String),
        StrNode::constant(StrSort::String),
        boolean(StrKind::Distinct, args),
    ];
    let model = vec![sw(&[]), sw(&[0x61]), None];
    seval5_exhausted(
        evaluate(&table, &model, &[2], &[], &live(), WorkBudget::new(20212)),
        2,
        20212,
    );
}

#[test]
fn boolean_root_scan_is_not_paid_by_the_initialization_credit() {
    let mut table = vec![
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
        StrNode::literal(StrKind::BoolLit, StrSort::Bool, StrPayload::Bool(true)),
    ];
    table.extend((0..100).map(|_| boolean(StrKind::And, vec![0, 1])));
    let roots: Vec<u32> = (0..table.len() as u32).collect();
    seval5_exhausted(
        evaluate(&table, &[], &roots, &[], &live(), WorkBudget::new(308)),
        0,
        308,
    );
}
