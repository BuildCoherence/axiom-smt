//! The check on the original assertions: a true model stands, a false one
//! or an unread term vetoes, and the standard's range and loop meanings
//! are the evaluator's.

use super::*;
use crate::check_control::CheckControl;
use crate::engine::strings::script::lower_script;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn verdict(assertions: &str, words: &[&str]) -> OriginalVerdict {
    let text = format!("(declare-const x String)(declare-const y String){assertions}(check-sat)");
    let lowered = lower_script(&text, &live()).unwrap();
    let words: Vec<Vec<CodePoint>> = words.iter().map(|w| word(w)).collect();
    check_originals(&lowered, &words, &live(), ORIGINAL_WORK)
}

#[test]
fn nary_integer_operations_fold_left_without_losing_operands() {
    for (term, answer) in [
        ("(+ (str.len x) 2 4)", "9"),
        ("(- (str.len x) 2 3)", "(- 2)"),
        ("(* (str.len x) 2 4)", "24"),
    ] {
        assert_eq!(
            verdict(&format!("(assert (= {term} {answer}))"), &["abc", ""]),
            OriginalVerdict::True,
        );
        assert_eq!(
            verdict(&format!("(assert (not (= {term} {answer})))"), &["abc", ""]),
            OriginalVerdict::Vetoed("the original assertion 0 is false".into()),
        );
    }
}

#[test]
fn regular_language_model_words_are_checked_in_string_to_regex() {
    for body in [
        "(assert (str.in_re \"a\" (str.to_re x)))",
        "(define-fun language ((v String)) RegLan (str.to_re v))\
         (assert (str.in_re \"a\" (language x)))",
    ] {
        assert_eq!(verdict(body, &["a", ""]), OriginalVerdict::True);
        assert_eq!(
            verdict(body, &["b", ""]),
            OriginalVerdict::Vetoed("the original assertion 0 is false".into())
        );
    }
}

#[test]
fn regular_language_model_words_are_checked_in_ranges() {
    for body in [
        "(assert (str.in_re \"m\" (re.range x y)))",
        "(define-fun language ((lo String) (hi String)) RegLan (re.range lo hi))\
         (assert (str.in_re \"m\" (language x y)))",
    ] {
        assert_eq!(verdict(body, &["a", "z"]), OriginalVerdict::True);
        assert_eq!(
            verdict(body, &["n", "z"]),
            OriginalVerdict::Vetoed("the original assertion 0 is false".into())
        );
    }
}

fn division_verdict(
    assertions: &str,
    numerator: &str,
    divisor: &str,
    budget: WorkBudget,
) -> OriginalVerdict {
    let text = format!(
        "(declare-const x String)(declare-const n Int)(declare-const d Int){assertions}(check-sat)"
    );
    let lowered = lower_script(&text, &live()).unwrap();
    let values = [
        ConstantValue::Word(word("abc")),
        ConstantValue::Int(ExactInteger::parse(numerator).unwrap()),
        ConstantValue::Int(ExactInteger::parse(divisor).unwrap()),
    ];
    check_values(&lowered, &values, &live(), budget)
}

#[test]
fn original_division_uses_euclidean_values_for_both_divisor_signs() {
    for (numerator, divisor, quotient) in [
        ("7", "2", "3"),
        ("-7", "2", "(- 4)"),
        ("7", "-2", "(- 3)"),
        ("-7", "-2", "4"),
    ] {
        let assertions = format!(
            "(assert (= (str.len x) 3))(assert (= (div n d) {quotient}))(assert (= (mod n d) 1))"
        );
        assert_eq!(
            division_verdict(&assertions, numerator, divisor, ORIGINAL_WORK),
            OriginalVerdict::True,
            "{numerator}, {divisor}"
        );
    }
}

#[test]
fn original_division_keeps_wide_values_exact() {
    assert_eq!(
        division_verdict(
            "(assert (= (div n d) (- 170141183460469231731687303715884105728)))\
             (assert (= (mod n d) 1))",
            "340282366920938463463374607431768211457",
            "-2",
            ORIGINAL_WORK,
        ),
        OriginalVerdict::True
    );
}

#[test]
fn original_division_folds_left_for_multiple_divisors() {
    assert_eq!(
        division_verdict(
            "(assert (= (div n d 2) 1))(assert (= (div n d (- 2)) (- 1)))",
            "7",
            "2",
            ORIGINAL_WORK,
        ),
        OriginalVerdict::True
    );
}

#[test]
fn original_division_false_results_veto_the_original_position() {
    for (assertions, position) in [
        ("(assert (= (str.len x) 3))(assert (= (div n d) 4))", 1),
        (
            "(assert (= (str.len x) 3))(assert (= (div n d) 3))(assert (= (mod n d) 0))",
            2,
        ),
    ] {
        assert_eq!(
            division_verdict(assertions, "7", "2", ORIGINAL_WORK),
            OriginalVerdict::Vetoed(format!("the original assertion {position} is false"))
        );
    }
}

#[test]
fn original_division_zero_divisors_are_incomplete() {
    for operator in ["div", "mod"] {
        for numerator in ["0", "7"] {
            let assertions = format!("(assert (= ({operator} n d) 0))");
            let result = division_verdict(&assertions, numerator, "0", ORIGINAL_WORK);
            assert!(
                matches!(&result, OriginalVerdict::Vetoed(reason)
                    if reason.starts_with("the evaluator gave Incomplete")
                        && reason.contains("ZeroDivisor")),
                "{operator}, {numerator}: {result:?}"
            );
        }
    }
}

#[test]
fn original_division_checks_operand_contracts() {
    for (term, refusal) in [
        ("(div)", "OperandCount"),
        ("(div n)", "OperandCount"),
        ("(mod n d 2)", "OperandCount"),
        ("(div x d)", "OperandSort"),
        ("(mod n x)", "OperandSort"),
    ] {
        let assertions = format!("(assert (= {term} 0))");
        let result = division_verdict(&assertions, "7", "2", ORIGINAL_WORK);
        assert!(
            matches!(&result, OriginalVerdict::Vetoed(reason)
                if reason.starts_with("the evaluator gave Refused") && reason.contains(refusal)),
            "{term}: {result:?}"
        );
    }
}

#[test]
fn original_division_respects_the_evaluation_work_bound() {
    let assertions = "(assert (= (div n d) 170141183460469231731687303715884105728))\
                      (assert (= (mod n d) 1))";
    let numerator = "340282366920938463463374607431768211457";
    let bounded = division_verdict(assertions, numerator, "2", WorkBudget::new(256));
    assert!(
        matches!(&bounded, OriginalVerdict::Vetoed(reason)
            if reason.starts_with("the evaluator gave Incomplete") && reason.contains("WorkBound")),
        "{bounded:?}"
    );
    assert_eq!(
        division_verdict(assertions, numerator, "2", ORIGINAL_WORK),
        OriginalVerdict::True
    );
}

#[test]
fn string_definitions_evaluate_parsed_lexical_bodies() {
    let text = "(declare-const x String)(declare-const y String)\
                (define-fun f ((p String)) String (let ((y \"inner\")) (str.++ p x y)))\
                (define-fun g ((q String)) String (f q))\
                (assert (let ((x \"caller\")) (= (g y) \"bainner\")))(check-sat)";
    let lowered = lower_script(text, &live()).unwrap();
    let values = [
        ConstantValue::Word(word("a")),
        ConstantValue::Word(word("b")),
    ];
    assert_eq!(
        check_values(&lowered, &values, &live(), ORIGINAL_WORK),
        OriginalVerdict::True
    );
}

#[test]
fn string_definitions_evaluate_originals_after_a_changed_expansion() {
    let mut lowered = lower_script(
        "(declare-const x String)(define-fun f ((p String)) String (str.++ p x))\
         (assert (= (f \"a\") \"ab\"))(check-sat)",
        &live(),
    )
    .unwrap();
    lowered.assertions[0] = Form::Sym("true".into());
    assert_eq!(
        check_values(
            &lowered,
            &[ConstantValue::Word(word("wrong"))],
            &live(),
            ORIGINAL_WORK,
        ),
        OriginalVerdict::Vetoed("the original assertion 0 is false".into())
    );
}

#[test]
fn string_definitions_evaluate_nullary_and_typed_numeric_bodies() {
    let lowered = lower_script(
        "(define-fun |1| () Int 2)\
         (define-fun f ((|1| Int)) Int (+ |1| 1))\
         (assert (= (f |1|) 3))(assert (= |1| 2))(check-sat)",
        &live(),
    )
    .unwrap();
    assert_eq!(
        check_values(&lowered, &[], &live(), ORIGINAL_WORK),
        OriginalVerdict::True
    );
}

#[test]
fn a_model_satisfying_every_original_stands() {
    assert_eq!(
        verdict(
            "(assert (= (str.++ x \"b\") (str.++ \"a\" y)))(assert (str.in_re x (re.* (str.to_re \"a\"))))",
            &["a", "b"]
        ),
        OriginalVerdict::True
    );
}

#[test]
fn a_false_original_vetoes() {
    assert_eq!(
        verdict("(assert (= x \"a\"))(assert (= y \"b\"))", &["a", "c"]),
        OriginalVerdict::Vetoed("the original assertion 1 is false".into())
    );
}

#[test]
fn a_term_the_check_does_not_read_vetoes() {
    assert_eq!(
        verdict("(assert (str.in_re x re.allcode))", &["a", ""]),
        OriginalVerdict::Vetoed("the original check does not read re.allcode".into())
    );
}

#[test]
fn a_model_missing_a_constant_vetoes() {
    let lowered = lower_script(
        "(declare-const x String)(assert (= x \"a\"))(check-sat)",
        &live(),
    )
    .unwrap();
    assert_eq!(
        check_originals(&lowered, &[], &live(), ORIGINAL_WORK),
        OriginalVerdict::Vetoed("a model without a word for every constant".into())
    );
}

#[test]
fn a_constant_of_another_sort_vetoes() {
    let lowered = lower_script("(declare-const b Bool)(assert b)(check-sat)", &live()).unwrap();
    assert_eq!(
        check_originals(&lowered, &[Vec::new()], &live(), ORIGINAL_WORK),
        OriginalVerdict::Vetoed("the constant b is not a String".into())
    );
}

#[test]
fn a_range_of_a_longer_word_is_empty() {
    assert_eq!(
        verdict("(assert (str.in_re x (re.range \"ab\" \"z\")))", &["b", ""]),
        OriginalVerdict::Vetoed("the original assertion 0 is false".into())
    );
    assert_eq!(
        verdict("(assert (str.in_re x (re.range \"a\" \"z\")))", &["b", ""]),
        OriginalVerdict::True
    );
}

#[test]
fn indexed_loops_and_powers_are_read() {
    assert_eq!(
        verdict(
            "(assert (str.in_re x ((_ re.loop 2 3) (str.to_re \"a\"))))(assert (str.in_re y ((_ re.^ 2) (str.to_re \"b\"))))",
            &["aaa", "bb"]
        ),
        OriginalVerdict::True
    );
    assert_eq!(
        verdict(
            "(assert (str.in_re x ((_ re.loop 3 2) (str.to_re \"a\"))))",
            &["aaa", ""]
        ),
        OriginalVerdict::Vetoed("the original assertion 0 is false".into())
    );
}

#[test]
fn a_stopped_control_stops_the_check() {
    let lowered = lower_script(
        "(declare-const x String)(assert (= x \"a\"))(check-sat)",
        &live(),
    )
    .unwrap();
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        },
        || std::time::Duration::from_millis(1),
    );
    assert!(matches!(
        check_originals(&lowered, &[word("a")], &stopped, ORIGINAL_WORK),
        OriginalVerdict::Stopped(_)
    ));
}

#[test]
fn original_contains_accepts_large_pinned_words() {
    let haystack = "a".repeat(80_000);
    let needle = "a".repeat(40_000);
    let text = format!(
        "(declare-const x String)(declare-const y String)\
         (assert (= x \"{haystack}\"))(assert (= y \"{needle}\"))\
         (assert (str.contains x y))(check-sat)"
    );
    let lowered = lower_script(&text, &live()).unwrap();
    let values = [
        ConstantValue::Word(word(&haystack)),
        ConstantValue::Word(word(&needle)),
    ];
    assert_eq!(
        check_values(&lowered, &values, &live(), ORIGINAL_WORK),
        OriginalVerdict::True
    );
}

#[test]
fn original_contains_keeps_stop_control_for_large_pinned_words() {
    let lowered = lower_script(
        "(declare-const x String)(declare-const y String)\
         (assert (str.contains x y))(check-sat)",
        &live(),
    )
    .unwrap();
    let values = [
        ConstantValue::Word(word(&"a".repeat(80_000))),
        ConstantValue::Word(word(&"a".repeat(40_000))),
    ];
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        },
        || std::time::Duration::from_millis(1),
    );
    assert!(matches!(
        check_values(&lowered, &values, &stopped, ORIGINAL_WORK),
        OriginalVerdict::Stopped(_)
    ));
}

#[test]
fn an_evaluation_stopped_by_its_work_bound_vetoes() {
    let text =
        "(declare-const x String)(assert (str.in_re x ((_ re.loop 500 500) (str.to_re \"ab\"))))";
    let lowered = lower_script(text, &live()).unwrap();
    let OriginalVerdict::Vetoed(reason) = check_originals(
        &lowered,
        &[word(&"ab".repeat(500))],
        &live(),
        WorkBudget::new(1),
    ) else {
        panic!("an evaluation past its work bound is no proof of the model");
    };
    assert!(
        reason.starts_with("the evaluator gave Incomplete"),
        "{reason}"
    );
}

#[test]
fn numerals_have_no_leading_zero() {
    assert!(is_numeral("0"));
    assert!(is_numeral("10"));
    assert!(!is_numeral("01"));
    assert!(!is_numeral(""));
    assert!(!is_numeral("1a"));
}
