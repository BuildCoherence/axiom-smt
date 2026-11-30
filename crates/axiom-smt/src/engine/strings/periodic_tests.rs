use super::*;
use crate::engine::strings::driver::{decide_script, ScriptAnswer};
use crate::engine::strings::script::lower_script;
use crate::query::{CancellationToken, CheckLimits};
use std::rc::Rc;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(period: &str, relation: &str) -> String {
    format!(
        "(set-logic QF_S)(declare-const x String)(declare-const y String)
         (assert (and (str.in_re x (re.* (str.to_re \"{period}\")))
                      (str.in_re y (re.* (str.to_re \"{period}\")))
                      {relation}))(check-sat)"
    )
}

#[test]
fn powers_commute_and_contain_dominated_products() {
    for period in ["a", "ab", "\\u{1f642}"] {
        for relation in [
            "(not (= (str.++ x y x) (str.++ y x x)))",
            "(distinct (str.++ x y) (str.++ y x))",
            "(not (str.contains (str.++ y x x) (str.++ x y)))",
            "(not (str.prefixof (str.++ x y) (str.++ y x x)))",
            "(not (str.suffixof (str.++ x y) (str.++ y x x)))",
        ] {
            let text = script(period, relation);
            let lowered = lower_script(&text, &live()).unwrap();
            assert!(refute(&lowered, &live()).is_some(), "{text}");
            assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
        }
    }
}

#[test]
fn literal_powers_and_empty_words_preserve_counts() {
    let text = script(
        "ab",
        "(not (= (str.++ x \"abab\" y \"\") (str.++ \"ab\" y x \"ab\")))",
    );
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Unsat);
    for relation in [
        "(not (= (str.++ x \"abab\") (str.++ x \"ab\")))",
        "(not (= (str.++ x \"ba\") (str.++ \"ab\" x)))",
        "(not (str.contains (str.++ x y) (str.++ y x x)))",
        "(not (str.prefixof (str.++ x y y) (str.++ y x)))",
    ] {
        let lowered = lower_script(&script("ab", relation), &live()).unwrap();
        assert!(refute(&lowered, &live()).is_none(), "{relation}");
    }
}

#[test]
fn checker_rejects_missing_changed_and_conditional_premises() {
    let text = script("ab", "(not (= (str.++ x y) (str.++ y x)))");
    let lowered = lower_script(&text, &live()).unwrap();
    let proof = cert::Proof {
        conflict: vec![0, 2],
        memberships: vec![vec![0, 0], vec![0, 1]],
    };
    assert!(cert::check(&lowered, &proof, &live()).is_some());
    let missing = cert::Proof {
        conflict: proof.conflict.clone(),
        memberships: vec![vec![0, 0]],
    };
    assert!(cert::check(&lowered, &missing, &live()).is_none());
    for changed in [
        text.replacen("(str.to_re \"ab\")", "(str.to_re \"ba\")", 1),
        text.replacen("(and", "(or", 1),
        text.replacen("(not (=", "(=", 1)
            .replacen("y x)))", "y x))", 1),
        text.replace("(declare-const y String)", "(declare-const y Int)"),
    ] {
        let lowered = lower_script(&changed, &live()).unwrap();
        assert!(
            cert::check(&lowered, &proof, &live()).is_none(),
            "{changed}"
        );
    }
    let disjunction = text.replacen("(and", "(or", 1);
    assert_eq!(
        decide_script(&disjunction, &live()).unwrap(),
        ScriptAnswer::Sat
    );
}

#[test]
fn a_repeated_variable_count_is_not_a_set() {
    let text = script("a", "(distinct (str.++ x x y) (str.++ y y x))");
    let lowered = lower_script(&text, &live()).unwrap();
    assert!(refute(&lowered, &live()).is_none());
}

#[test]
fn cancellation_and_local_work_never_create_a_refutation() {
    let text = script("ab", "(not (= (str.++ x y) (str.++ y x)))");
    let lowered = lower_script(&text, &live()).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(refute(&lowered, &control).is_none());
    let parent = live();
    assert!(refute(&lowered, &parent.within_work(1)).is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn changed_expansions_cannot_supply_periodic_assumptions() {
    let text = script("ab", "(not (= (str.++ x y) (str.++ y x)))");
    let original = text.replacen("(and", "(or", 1);
    let mut lowered = lower_script(&original, &live()).unwrap();
    lowered.assertions = lower_script(&text, &live()).unwrap().assertions;
    assert!(matches!(
        super::super::decide_lowered(&lowered, &live()).unwrap(),
        ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn periodic_certificates_agree_with_concrete_original_evaluation() {
    use crate::engine::strings::original::{check_originals, OriginalVerdict, ORIGINAL_WORK};

    for period in ["a", "ab"] {
        for relation in [
            "(not (= (str.++ x y x) (str.++ y x x)))",
            "(not (str.contains (str.++ y x x) (str.++ x y)))",
            "(not (str.prefixof (str.++ x y) (str.++ y x x)))",
        ] {
            let lowered = lower_script(&script(period, relation), &live()).unwrap();
            assert!(refute(&lowered, &live()).is_some());
            for x in 0..4 {
                for y in 0..4 {
                    let words: Vec<_> = [x, y]
                        .into_iter()
                        .map(|n| {
                            period
                                .repeat(n)
                                .chars()
                                .map(|c| CodePoint::new(c as u32).unwrap())
                                .collect()
                        })
                        .collect();
                    assert_eq!(
                        check_originals(&lowered, &words, &live(), ORIGINAL_WORK),
                        OriginalVerdict::Vetoed("the original assertion 0 is false".into())
                    );
                }
            }
        }
    }
}
