//! The strings driver: script text to answer, every path.

use std::time::Duration;

use super::*;
use crate::engine::strings::stab::IncompleteReason;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn answer(assertions: &str) -> ScriptAnswer {
    decide_script(
        &format!(
            "(set-logic QF_S)(declare-const x String)(declare-fun y () String){assertions}(check-sat)(exit)"
        ),
        &live(),
    )
    .unwrap()
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

#[test]
fn a_word_equation_is_sat() {
    assert_eq!(
        answer("(assert (= (str.++ x \"b\") (str.++ \"a\" y)))"),
        ScriptAnswer::Sat
    );
}

#[test]
fn equal_length_prefixes_must_have_matching_literal_counts() {
    assert_eq!(
        answer(r#"(assert (= (str.++ x "a") (str.++ "b" x)))"#),
        ScriptAnswer::Unsat
    );
    assert_eq!(
        answer(r#"(assert (= (str.++ x "ba" y "cc") (str.++ "ab" y x "d")))"#),
        ScriptAnswer::Unsat
    );
    assert_eq!(
        answer(r#"(assert (= (str.++ x "ba" y) (str.++ "ab" x y)))"#),
        ScriptAnswer::Sat
    );
}

#[test]
fn counted_regex_candidates_are_judged_on_the_originals() {
    let text = r#"(set-logic QF_SLIA)(declare-const x String)
        (assert (str.in_re x ((_ re.loop 5000 5000) (str.to_re "a"))))
        (assert (= (str.len x) 5000))(check-sat)"#;
    let lowered = lower_script(text, &live()).unwrap();
    let candidate = super::super::regex_candidate::model(&lowered, &live()).unwrap();
    assert_eq!(candidate[0], word(&"a".repeat(5000)));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    PLANTED.with(|planted| planted.set(true));
    let result = decide_script(
        text,
        &Rc::new(CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_millis(50)),
            ..CheckLimits::default()
        })),
    );
    PLANTED.with(|planted| planted.set(false));
    assert!(!matches!(
        result,
        Ok(ScriptAnswer::Sat | ScriptAnswer::Unsat)
    ));
}

#[test]
fn a_failed_regex_candidate_supplies_no_refutation() {
    let text = r#"(declare-const x String)
        (assert (str.in_re x ((_ re.loop 2 2) (re.union (str.to_re "a") (str.to_re "b")))))
        (assert (not (= x "aa")))(check-sat)"#;
    let lowered = lower_script(text, &live()).unwrap();
    let candidate = super::super::regex_candidate::model(&lowered, &live()).unwrap();
    assert_eq!(candidate[0], word("aa"));
    assert!(matches!(
        super::super::original::check_originals(&lowered, &candidate, &live(), ORIGINAL_WORK),
        OriginalVerdict::Vetoed(_)
    ));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn regex_candidates_bound_word_growth_and_resolve_equations() {
    let text = r#"(declare-const x String)(declare-const y String)(declare-const z String)
        (assert (str.in_re x ((_ re.^ 100) (re.range "a" "z"))))
        (assert (= y "!"))(assert (= z (str.++ x y)))(check-sat)"#;
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    let lowered = lower_script(text, &live()).unwrap();
    let model = super::super::regex_candidate::model(&lowered, &live()).unwrap();
    assert_eq!(model[2], word(&format!("{}!", "a".repeat(100))));
    let too_long = text.replace("100", "4294967295");
    let lowered = lower_script(&too_long, &live()).unwrap();
    assert!(super::super::regex_candidate::model(&lowered, &live()).is_none());
}

#[test]
fn regular_language_definition_doubling_stays_within_expansion_bound() {
    let mut text = String::from("(set-logic QF_S)(declare-const R0 RegLan)");
    for index in 1..=40 {
        text.push_str(&format!("(declare-const R{index} RegLan)"));
    }
    text.push_str("(assert (= R0 (str.to_re \"a\")))");
    for index in 1..=40 {
        let previous = index - 1;
        text.push_str(&format!(
            "(assert (= R{index} (re.++ R{previous} R{previous})))"
        ));
    }
    text.push_str("(assert (str.in_re \"b\" R40))(check-sat)");
    assert!(matches!(
        decide_script(&text, &live()).unwrap(),
        ScriptAnswer::Unknown(UnknownWhy::Outside(reason)) if reason.contains("work bound")
    ));
}

#[test]
fn regular_language_replay_keeps_nonrecursive_definition_scopes() {
    let text = "(set-logic QF_S)(declare-const R RegLan)
                (define-fun twice ((r RegLan)) RegLan (re.++ r r))
                (assert (= R (twice (str.to_re \"a\"))))
                (assert (not (str.in_re \"aa\" R)))(check-sat)";
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Unsat);
    let lowered = lower_script(text, &live()).unwrap();
    let mut reduced = super::super::reglan::reduce(&lowered, &live())
        .unwrap()
        .unwrap();
    reduced
        .reglan
        .as_mut()
        .unwrap()
        .originals
        .assertion_definitions
        .pop();
    assert!(super::super::reglan::verify(&reduced, &live()).is_err());
}

#[test]
fn non_chain_free_commutation_finds_a_checked_candidate() {
    let control = live();
    let lowered = lower_script(
        "(declare-const x String)
         (assert (= (str.++ x \"a\") (str.++ \"a\" x)))
         (assert (str.in_re x (re.+ (str.to_re \"a\"))))",
        &control,
    )
    .unwrap();
    assert!(matches!(
        decide_problem(&problem_of(&lowered).unwrap(), &control).unwrap(),
        StringDecision::Unknown {
            stab: StabDeclined::Incomplete(IncompleteReason::NotChainFree),
            ..
        }
    ));
    assert_eq!(
        decide_lowered(&lowered, &control).unwrap(),
        ScriptAnswer::Sat
    );
}

#[test]
fn regular_language_models_keep_definition_time_globals() {
    for declarations in [
        "(declare-const R RegLan)(define-fun selected () String \"a\")",
        "(declare-const R RegLan)(declare-const z String)\
         (define-fun selected () String \"a\")",
        "(declare-const R RegLan)(define-fun selected () String \"a\")\
         (declare-const z String)",
    ] {
        let text = format!(
            "(set-logic QF_S){declarations}\
             (assert (= R (str.to_re \"a\")))\
             (assert (str.in_re selected R))(check-sat)"
        );
        assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Sat);
    }
}

#[test]
fn non_chain_free_candidate_failure_does_not_publish_a_refutation() {
    // The counts agree, so there is no prefix refutation. Failure to
    // construct a word still cannot establish a contradiction.
    let result = answer(r#"(assert (= (str.++ x "aabb") (str.++ "abab" x)))"#);
    assert!(matches!(result, ScriptAnswer::Unknown(_)), "{result:?}");
}

#[test]
fn boolean_non_chain_free_equations_find_a_checked_candidate() {
    assert_eq!(
        answer(
            "(assert (= (str.++ x \"a\") (str.++ \"a\" x)))\
             (assert (str.in_re x (re.+ (str.to_re \"a\"))))\
             (assert (= y \"a\"))(assert (str.contains x y))"
        ),
        ScriptAnswer::Sat
    );
}

#[test]
fn boolean_non_chain_free_candidates_check_every_original_assertion() {
    let result = answer(
        "(assert (= (str.++ x \"a\") (str.++ \"a\" x)))\
         (assert (str.in_re x (re.+ (str.to_re \"a\"))))\
         (assert (= y \"b\"))(assert (str.contains x y))",
    );
    assert!(matches!(result, ScriptAnswer::Unknown(_)), "{result:?}");
}

#[test]
fn non_chain_free_candidates_require_original_evaluation() {
    let assertions = "(assert (= (str.++ x \"a\") (str.++ \"a\" x)))
                      (assert (str.in_re x (re.+ (str.to_re \"a\"))))";
    assert_eq!(answer(assertions), ScriptAnswer::Sat);
    PLANTED.with(|planted| planted.set(true));
    let result = answer(assertions);
    PLANTED.with(|planted| planted.set(false));
    assert!(matches!(result, ScriptAnswer::Unknown(_)), "{result:?}");
}

#[test]
fn non_chain_free_candidate_search_preserves_a_stop() {
    let control = live();
    let lowered = lower_script(
        "(declare-const x String)(assert (= (str.++ x \"a\") (str.++ \"a\" x)))",
        &control,
    )
    .unwrap();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    }));
    assert_eq!(
        super::super::boolean::conjunctive_candidate(
            &lowered,
            &stopped,
            &LengthSearch::new(&lowered, &stopped),
        ),
        Some(Recovery::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn extended_search_finds_a_model_after_original_predicate_vetoes() {
    let mut script = String::from(
        "(declare-const x String)(declare-const y String)
         (assert (= y \"a\"))(assert (not (str.contains x y)))(assert (or",
    );
    for value in 0..300 {
        script.push_str(&format!(" (= x \"bad{value}a\")"));
    }
    script.push_str(" (= x \"hit\")))");
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(30)),
        ..CheckLimits::default()
    }));
    assert_eq!(decide_script(&script, &control).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn extended_search_preserves_cancellation() {
    let lowered = lower_script("(declare-const n Int)(assert (> n 0))", &live()).unwrap();
    let skeleton = super::super::boolean::extended_skeleton(&lowered).unwrap();
    let token = crate::query::CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    assert_eq!(
        super::super::boolean::search(&lowered, &skeleton, &control).unwrap(),
        ScriptAnswer::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn a_certified_empty_membership_is_unsat() {
    assert_eq!(
        answer("(assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))"),
        ScriptAnswer::Unsat
    );
}

#[test]
fn an_unsat_decision_requires_its_input_binding() {
    let control = live();
    let lowered = lower_script(
        "(declare-const x String)(assert (str.in_re x re.none))",
        &control,
    )
    .unwrap();
    let problem = problem_of(&lowered).unwrap();
    let decision = decide_problem(&problem, &control).unwrap();
    assert_eq!(
        publish(
            &lowered,
            decision.clone(),
            &control,
            || Ok(()),
            |_| panic!()
        ),
        ScriptAnswer::Unsat
    );
    assert!(matches!(
        publish(
            &lowered,
            decision,
            &control,
            || Err("changed source".into()),
            |_| panic!()
        ),
        ScriptAnswer::Unknown(UnknownWhy::Vetoed(_))
    ));
}

#[test]
fn a_regular_refutation_binds_despite_integer_constraints() {
    assert_eq!(
        decide_script("(declare-const x String)(declare-const n Int)(assert (str.in_re x re.none))(assert (= n 0))", &live()).unwrap(),
        ScriptAnswer::Unsat
    );
}

#[test]
fn aliased_memberships_publish_the_bound_closure() {
    for (right, expected) in [("a", ScriptAnswer::Sat), ("b", ScriptAnswer::Unsat)] {
        let script = format!(
            "(declare-const unused String)(declare-const x String)
             (declare-const y String)(declare-const z String)
             (assert (and (= x y) (= y z)
                 (str.in_re x (str.to_re \"a\"))
                 (str.in_re z (str.to_re \"{right}\"))))"
        );
        assert_eq!(decide_script(&script, &live()).unwrap(), expected);
    }
}

#[test]
fn regular_subsets_refute_only_positive_conjuncts() {
    for needle in ["'", "\"\"", "<"] {
        let contains = format!("(str.in_re x (re.++ re.all (str.to_re \"{needle}\") re.all))");
        let script = format!(
            "(declare-const n Int)(declare-const x String)
             (assert (and {contains} (not {contains}) (< 20 (str.len x))))"
        );
        assert_eq!(
            decide_script(&script, &live()).unwrap(),
            ScriptAnswer::Unsat
        );
    }
    for assertion in [
        "(assert (or (str.in_re x re.none) (= x \"a\")))",
        "(assert (not (= x \"a\")))",
        "(assert (= (str.len x) 3))",
    ] {
        let lowered =
            lower_script(&format!("(declare-const x String){assertion}"), &live()).unwrap();
        assert_eq!(subset_refutation(&lowered, &live()).unwrap(), None);
    }
}

#[test]
fn regular_subsets_bind_literal_equalities_in_both_orders() {
    for pin in ["(= x \"a\")", "(= \"a\" x)", "(= x (str.++ \"\" \"a\"))"] {
        let script = format!(
            "(declare-const n Int)(declare-const x String)
             (assert {pin})(assert (str.in_re x (str.to_re \"b\")))(assert (= n 0))"
        );
        assert_eq!(
            decide_script(&script, &live()).unwrap(),
            ScriptAnswer::Unsat
        );
    }
    let lowered = lower_script("(declare-const x String)(assert (= x \"a\"))", &live()).unwrap();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    }));
    assert!(matches!(
        subset_refutation(&lowered, &stopped).unwrap(),
        Some(ScriptAnswer::Stopped(_))
    ));
}

#[test]
fn a_script_without_parsed_assertions_cannot_publish() {
    let mut lowered =
        lower_script("(declare-const x String)(assert (= x \"a\"))", &live()).unwrap();
    lowered.originals = None;
    assert!(matches!(
        decide_lowered(&lowered, &live()).unwrap(),
        ScriptAnswer::Unknown(UnknownWhy::Vetoed(_))
    ));
}

#[test]
fn a_range_of_a_longer_word_is_the_empty_language() {
    assert_eq!(
        answer("(assert (str.in_re x (re.range \"ab\" \"z\")))"),
        ScriptAnswer::Unsat
    );
}

#[test]
fn a_checked_pin_closure_is_unsat() {
    assert_eq!(
        answer("(assert (= x \"a\"))(assert (str.in_re x (str.to_re \"b\")))"),
        ScriptAnswer::Unsat
    );
}

#[test]
fn outside_input_is_a_reasoned_unknown() {
    for assertions in [
        "(assert (= (str.to_code x) 1))",
        "(push 1)(assert (= x y))",
        "(assert (= x \"a\")",
    ] {
        let answer = answer(assertions);
        assert!(
            matches!(answer, ScriptAnswer::Unknown(UnknownWhy::Outside(_))),
            "{assertions}: {answer:?}"
        );
    }
}

#[test]
fn nonconstant_predicates_allow_unused_boolean_declarations() {
    assert_eq!(
        answer("(declare-const b Bool)(assert (str.contains x y))"),
        ScriptAnswer::Sat
    );
}

#[test]
fn the_letter_class_is_sat() {
    let text = "(set-logic QF_S)(declare-const y String)(declare-const y1 String)(declare-const x String)(declare-const z String)(assert (= y1 (str.replace_all y \"u\" \"A\")))(assert (= x (str.replace_all y1 \"a\" \"T\")))(assert (= x \"ATT\"))(assert (= z \"ua\"))(assert (str.contains y z))(check-sat)";
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn a_stopped_control_is_stopped() {
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        },
        || Duration::from_millis(1),
    ));
    let answer = decide_script(
        "(declare-const x String)(assert (= x \"a\"))(check-sat)",
        &control,
    )
    .unwrap();
    assert!(matches!(answer, ScriptAnswer::Stopped(_)), "{answer:?}");
}

#[test]
fn a_model_false_on_an_original_is_vetoed() {
    let lowered = crate::engine::strings::script::lower_script(
        "(declare-const x String)(assert (= x \"a\"))(check-sat)",
        &live(),
    )
    .unwrap();
    assert_eq!(
        publish_sat(&lowered, &[ConstantValue::Word(word("a"))], &live()),
        ScriptAnswer::Sat
    );
    assert_eq!(
        publish_sat(&lowered, &[ConstantValue::Word(word("az"))], &live()),
        ScriptAnswer::Unknown(UnknownWhy::Vetoed(
            "the original assertion 0 is false".into()
        ))
    );
}

#[test]
fn model_words_follow_the_declaration_order() {
    let model = StringModel::Stab(vec![(1, word("b")), (0, word("a"))]);
    assert_eq!(
        model_words(&model, 3),
        vec![word("a"), word("b"), Vec::new()]
    );
}

/// The route's adapter: commands one at a time, a check of what was read.
#[test]
fn a_script_handed_over_command_by_command_is_decided() {
    let text = "(declare-const x String)(assert (= (str.++ x \"b\") \"ab\"))";
    let mut script = StringScript::default();
    for expr in crate::engine::strings::script::read_forms(text).unwrap() {
        script.command(&expr, text);
    }
    assert_eq!(script.check(&live()).unwrap(), ScriptAnswer::Sat);
    let more = "(assert (= x \"b\"))";
    for expr in crate::engine::strings::script::read_forms(more).unwrap() {
        script.command(&expr, more);
    }
    assert_ne!(script.check(&live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn an_undecodable_command_makes_the_check_unknown() {
    let text = "(declare-const x String)(assert (= x x))";
    let mut script = StringScript::default();
    for expr in crate::engine::strings::script::read_forms(text).unwrap() {
        script.command(&expr, text);
    }
    assert_eq!(script.check(&live()).unwrap(), ScriptAnswer::Sat);
    // The literal's span points past a source that does not hold it.
    let unread = "(assert (= x \"A\"))";
    for expr in crate::engine::strings::script::read_forms(unread).unwrap() {
        script.command(&expr, "");
    }
    assert!(matches!(
        script.check(&live()).unwrap(),
        ScriptAnswer::Unknown(UnknownWhy::Outside(_))
    ));
}

/// `re.diff` is left-associative over every operand: "b" is outside
/// `(re.diff re.all "a" "b")`, and inside it only if the last operand is
/// dropped.
#[test]
fn re_diff_takes_every_operand() {
    assert_eq!(
        answer(
            "(assert (not (str.in_re x (re.diff re.all (str.to_re \"a\") (str.to_re \"b\")))))(assert (str.in_re x (str.to_re \"b\")))"
        ),
        ScriptAnswer::Sat
    );
    assert_eq!(
        answer(
            "(assert (str.in_re x (re.diff re.all (str.to_re \"a\") (str.to_re \"b\"))))(assert (str.in_re x (str.to_re \"b\")))"
        ),
        ScriptAnswer::Unsat
    );
}

/// A regular operator with the wrong number of operands, or a name outside
/// the standard, is not read.
#[test]
fn regular_operators_take_exactly_their_arity() {
    for regex in [
        "(re.comp (str.to_re \"a\") (str.to_re \"b\"))",
        "(re.* (str.to_re \"a\") (str.to_re \"b\"))",
        "(str.to_re \"a\" \"b\")",
        "(re.union (str.to_re \"a\"))",
        "((_ re.loop 1 2) (str.to_re \"a\") (str.to_re \"b\"))",
        "((re.loop 1 2) (str.to_re \"a\"))",
        "((x re.loop 1 2) (str.to_re \"a\"))",
        "((_ re.loop |01| 2) (str.to_re \"a\"))",
        "((_ re.loop 01 2) (str.to_re \"a\"))",
        "re.allcode",
        "(re.concat (str.to_re \"a\") (str.to_re \"b\"))",
    ] {
        let answer = answer(&format!("(assert (str.in_re x {regex}))"));
        assert!(
            matches!(answer, ScriptAnswer::Unknown(UnknownWhy::Outside(_))),
            "{regex}: {answer:?}"
        );
    }
}

/// A decider's SAT whose model is false on an original is vetoed.
#[test]
fn a_planted_false_original_vetoes_sat() {
    let script = "(assert (= x \"ab\"))";
    assert_eq!(answer(script), ScriptAnswer::Sat);
    PLANTED.with(|planted| planted.set(true));
    let vetoed = answer(script);
    PLANTED.with(|planted| planted.set(false));
    assert_eq!(
        vetoed,
        ScriptAnswer::Unknown(UnknownWhy::Vetoed(
            "the original assertion 0 is false".into()
        ))
    );
}

const LENGTHS: &str = "(set-logic QF_SLIA)(declare-const x String)(declare-const n Int)";

/// A length model gives each Int constant its integer, and the original
/// assertions judge it.
#[test]
fn a_length_model_gives_each_integer_constant_its_value() {
    let script = format!(
        "{LENGTHS}(assert (= n (+ (str.len x) 2)))(assert (str.in_re x (str.to_re \"ab\")))(check-sat)"
    );
    assert_eq!(decide_script(&script, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn a_long_length_witness_is_checked_on_the_original_script() {
    let script = format!("{LENGTHS}(assert (= (str.len x) 100001))(check-sat)");
    assert_eq!(decide_script(&script, &live()).unwrap(), ScriptAnswer::Sat);
}

/// A length SAT whose model is false on an original is vetoed.
#[test]
fn a_planted_false_original_vetoes_a_length_sat() {
    let script = format!("{LENGTHS}(assert (= (str.len x) 2))(assert (>= n 0))(check-sat)");
    assert_eq!(decide_script(&script, &live()).unwrap(), ScriptAnswer::Sat);
    PLANTED.with(|planted| planted.set(true));
    let vetoed = decide_script(&script, &live());
    PLANTED.with(|planted| planted.set(false));
    assert!(
        matches!(vetoed, Ok(ScriptAnswer::Unknown(UnknownWhy::Vetoed(_)))),
        "{vetoed:?}"
    );
}

/// A string script the stabilization readers refuse stays with the Boolean
/// layer unless it states integers.
#[test]
fn only_a_script_stating_integers_goes_to_the_length_kernel() {
    let boolean = "(set-logic QF_S)(declare-const x String)(assert (or (str.in_re x (str.to_re \"a\")) (str.in_re x (str.to_re \"b\"))))(check-sat)";
    assert_eq!(decide_script(boolean, &live()).unwrap(), ScriptAnswer::Sat);
    let lengths = format!("{LENGTHS}(assert (= (str.len x) 2))(check-sat)");
    assert_eq!(decide_script(&lengths, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn length_recovery_runs_once_and_disables_nested_recovery() {
    let control = live();
    let lowered = lower_script("(assert true)", &control).unwrap();
    let search = LengthSearch::new(&lowered, &control);
    let result = search.recover_with(|alternate| {
        assert_eq!(alternate.policy, IntegerPolicy::FirstEligible);
        assert!(alternate
            .recover_with(|_| panic!("nested recovery"))
            .is_none());
        Ok(ScriptAnswer::Sat)
    });
    assert_eq!(result, Some(Recovery::Sat));
    assert!(search.recover_with(|_| panic!("second recovery")).is_none());
}

#[test]
fn length_recovery_discards_refutations_unknowns_and_errors() {
    let control = live();
    let lowered = lower_script("(assert true)", &control).unwrap();
    for result in [
        Ok(ScriptAnswer::Unsat),
        Ok(ScriptAnswer::Unknown(UnknownWhy::Boolean(
            "unfinished".into(),
        ))),
        Err(NfaError::Invalid(
            crate::engine::nfa::NfaInvalid::SizeOverflow,
        )),
    ] {
        let search = LengthSearch::new(&lowered, &control);
        assert_eq!(search.recover_with(|_| result), None);
        assert!(search.recover_with(|_| panic!("second recovery")).is_none());
    }
}

#[test]
fn length_recovery_keeps_a_stop_even_after_a_checked_sat() {
    let token = crate::query::CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let lowered = lower_script("(assert true)", &control).unwrap();
    let search = LengthSearch::new(&lowered, &control);
    assert_eq!(
        search.recover_with(|_| {
            token.cancel();
            Ok(ScriptAnswer::Sat)
        }),
        Some(Recovery::Stopped(StopReason::Cancelled))
    );
    let control = live();
    let search = LengthSearch::new(&lowered, &control);
    assert_eq!(
        search.recover_with(|_| Ok(ScriptAnswer::Stopped(StopReason::TimedOut))),
        Some(Recovery::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn length_recovery_requires_the_original_evaluator_for_sat() {
    let control = live();
    let lowered = lower_script(
        "(declare-const x String)(declare-const n Int)(assert (= (str.len x) 2))(assert (>= n 0))",
        &control,
    )
    .unwrap();
    assert_eq!(
        LengthSearch::new(&lowered, &control).recover(),
        Some(Recovery::Sat)
    );
    PLANTED.with(|planted| planted.set(true));
    let result = LengthSearch::new(&lowered, &control).recover();
    PLANTED.with(|planted| planted.set(false));
    assert_eq!(result, None);
}

mod parsed_binding {
    use crate::check_control::CheckControl;
    use crate::engine::strings::binding::problem;
    use crate::engine::strings::original::{check_originals, OriginalVerdict, ORIGINAL_WORK};
    use crate::engine::strings::script::lower_script;
    use crate::engine::strings::script::Lowered;
    use crate::engine::strings::stab_reader::Problem;
    use crate::engine::strings::RegExpr;
    use crate::query::CheckLimits;
    use crate::regular_language::CodePoint;

    fn live() -> CheckControl {
        CheckControl::new(&CheckLimits::default())
    }

    fn lower(assertions: &str) -> Lowered {
        lower_script(
            &format!("(declare-const x String){assertions}(check-sat)"),
            &live(),
        )
        .unwrap()
    }

    fn word(value: &str) -> Vec<CodePoint> {
        value
            .chars()
            .map(|c| CodePoint::new(c as u32).unwrap())
            .collect()
    }

    #[test]
    fn parsed_assertions_reject_eight_translation_slips() {
        for (name, assertions, good, bad) in [
            (
                "nested scope",
                "(assert (let ((v \"outer\")) (let ((v \"inner\")) (= x v))))",
                "inner",
                "outer",
            ),
            (
                "concatenation operands",
                "(assert (= x (str.++ \"a\" \"b\")))",
                "ab",
                "ba",
            ),
            (
                "substring operands",
                "(assert (= x (str.substr \"abc\" 1 2)))",
                "bc",
                "c",
            ),
            (
                "replacement operands",
                "(assert (= x (str.replace \"aba\" \"a\" \"x\")))",
                "xba",
                "aba",
            ),
            ("length offset", "(assert (= (str.len x) 2))", "ab", "abc"),
            (
                "character offset",
                "(assert (= (str.at x 1) \"b\"))",
                "abc",
                "acb",
            ),
            (
                "regex constructor",
                "(assert (str.in_re x (re.++ (str.to_re \"a\") (str.to_re \"b\"))))",
                "ab",
                "a",
            ),
            (
                "dropped assertion",
                "(assert (str.contains x \"a\"))(assert (str.contains x \"b\"))",
                "ab",
                "a",
            ),
        ] {
            let mut lowered = lower(assertions);
            assert_eq!(
                check_originals(&lowered, &[word(good)], &live(), ORIGINAL_WORK),
                OriginalVerdict::True,
                "{name}"
            );
            lowered.assertions.clear();
            assert!(
                matches!(
                    check_originals(&lowered, &[word(bad)], &live(), ORIGINAL_WORK),
                    OriginalVerdict::Vetoed(_)
                ),
                "{name}"
            );
        }
    }

    #[test]
    fn simultaneous_bindings_and_regex_aliases_evaluate_without_expansion() {
        for assertion in [
        "(assert (let ((a \"a\")) (let ((a \"b\") (b a)) (= x (str.++ a b)))))",
        "(assert (let ((w (str.++ \"b\" \"a\"))) (let ((r (str.to_re w))) (str.in_re x r))))",
        "(assert (let ((lo \"a\") (hi \"z\")) (str.in_re x (re.++ (re.range lo hi) (str.to_re lo)))))",
    ] {
        let lowered = lower(assertion);
        assert_eq!(check_originals(&lowered, &[word("ba")], &live(), ORIGINAL_WORK), OriginalVerdict::True);
    }
    }

    #[test]
    fn source_binding_rejects_changed_scope_operands_and_missing_assertions() {
        let mut lowered = lower("(assert (let ((v \"outer\")) (let ((v \"inner\")) (= x v))))");
        let originals = lowered.originals.clone().unwrap();
        assert!(originals.matches(&lowered, &live()).is_ok());
        lowered.assertions[0] = lower("(assert (= x \"outer\"))").assertions.remove(0);
        assert!(originals.matches(&lowered, &live()).is_err());
        lowered.assertions.clear();
        assert!(originals.matches(&lowered, &live()).is_err());
        lowered.declarations.clear();
        assert!(originals.matches(&lowered, &live()).is_err());
    }

    #[test]
    fn system_binding_rejects_swapped_pieces_regexes_indices_and_missing_atoms() {
        let lowered = lower("(assert (= (str.++ x \"b\") \"ab\"))(assert (str.in_re x (re.++ (str.to_re \"a\") (re.opt (str.to_re \"b\")))))");
        let make = || crate::engine::strings::stab_reader::problem_of(&lowered).unwrap();
        assert!(problem(&lowered, &make(), &live()).is_ok());
        let Problem::Equations(mut system) = make() else {
            panic!()
        };
        system.equations[0].lhs.reverse();
        assert!(problem(&lowered, &Problem::Equations(system), &live()).is_err());
        let Problem::Equations(mut system) = make() else {
            panic!()
        };
        system.memberships[0].expr = RegExpr::None;
        assert!(problem(&lowered, &Problem::Equations(system), &live()).is_err());
        let Problem::Equations(mut system) = make() else {
            panic!()
        };
        system.memberships[0].idx = 0;
        assert!(problem(&lowered, &Problem::Equations(system), &live()).is_err());
        let Problem::Equations(mut system) = make() else {
            panic!()
        };
        system.equations.clear();
        assert!(problem(&lowered, &Problem::Equations(system), &live()).is_err());
    }

    #[test]
    fn every_regular_constructor_binds_independently() {
        for expression in [
            "re.none",
            "re.all",
            "re.allchar",
            "(str.to_re \"a\")",
            "(re.range \"a\" \"z\")",
            "(re.range \"ab\" \"z\")",
            "(re.comp re.none)",
            "(re.* re.allchar)",
            "(re.+ re.allchar)",
            "(re.opt re.allchar)",
            "((_ re.^ 2) re.allchar)",
            "((_ re.loop 1 3) re.allchar)",
            "(re.++ re.allchar re.allchar re.allchar)",
            "(re.union re.none re.all re.allchar)",
            "(re.inter re.all re.allchar)",
            "(re.diff re.all re.none re.allchar)",
        ] {
            let lowered = lower(&format!("(assert (not (str.in_re x {expression})))"));
            let parsed = crate::engine::strings::stab_reader::problem_of(&lowered).unwrap();
            assert!(problem(&lowered, &parsed, &live()).is_ok(), "{expression}");
        }
    }
    #[test]
    fn letter_inverse_binding_rejects_changed_images_operators_and_citations() {
        use crate::engine::strings::binding::rewrite_memberships;
        use crate::engine::strings::stab_letter_cert::{derive, LetterRewrite};
        let declarations = "(declare-const y String)(declare-const y1 String)(declare-const x String)(declare-const z String)";
        let atoms = [
            "(= y1 (str.replace_all y \"u\" \"A\"))",
            "(= x (str.replace_all y1 \"a\" \"T\"))",
            "(= x \"TTT\")",
            "(= z \"u\")",
            "(str.contains y z)",
        ];
        let source = format!(
            "{declarations}{}(check-sat)",
            atoms
                .iter()
                .map(|a| format!("(assert {a})"))
                .collect::<String>()
        );
        let lowered = lower_script(&source, &live()).unwrap();
        let rewrite = LetterRewrite {
            source: 0,
            chain: vec![0, 1],
            pin: 2,
            containment: 4,
            needle_pin: Some(3),
        };
        let system = derive(&lowered.declarations, &lowered.assertions, &rewrite).unwrap();
        assert!(rewrite_memberships(&lowered, &rewrite, &system.memberships, &live()).is_ok());
        let crate::engine::strings::stab::Answer::Unsat {
            membership_certificate: Some(checked),
            ..
        } = crate::engine::strings::stab::decide_system(
            &system,
            crate::engine::nfa::NfaBudget::unbounded(),
            &live(),
        )
        .unwrap()
        else {
            panic!("expected a checked empty intersection")
        };
        assert!(
            crate::engine::strings::binding::checked_rewrite(&lowered, &checked, &live()).is_err()
        );
        assert!(crate::engine::strings::binding::checked_rewrite(
            &lowered,
            &checked.with_rewrite(rewrite.clone()),
            &live()
        )
        .is_ok());

        let grouped = lower_script(
            &format!(
                "{declarations}(assert (and {}))(check-sat)",
                atoms.join(" ")
            ),
            &live(),
        )
        .unwrap();
        assert!(rewrite_memberships(&grouped, &rewrite, &system.memberships, &live()).is_ok());
        let mut wrong = system.memberships.clone();
        wrong[0].expr = RegExpr::ToRe { word: word("TTT") };
        assert!(rewrite_memberships(&lowered, &rewrite, &wrong, &live()).is_err());
        let mut wrong = system.memberships.clone();
        wrong[0].expr = crate::engine::strings::stab_letter_cert::inverse_memberships(
            0,
            &[],
            &word("TTT"),
            &word("u"),
        )[0]
        .expr
        .clone();
        assert!(rewrite_memberships(&lowered, &rewrite, &wrong, &live()).is_err());
        let mut renamed = system.memberships.clone();
        for membership in &mut renamed {
            membership.var = 2;
        }
        assert!(rewrite_memberships(&lowered, &rewrite, &renamed, &live()).is_ok());
        renamed[1].var = 1;
        assert!(rewrite_memberships(&lowered, &rewrite, &renamed, &live()).is_err());
        let reordered = source.replace(declarations, "(declare-const z String)(declare-const x String)(declare-const y1 String)(declare-const y String)");
        assert!(matches!(
            crate::engine::strings::driver::decide_script(&reordered, &std::rc::Rc::new(live()))
                .unwrap(),
            crate::engine::strings::driver::ScriptAnswer::Unsat
        ));
        let mut wrong = system.memberships.clone();
        wrong[1].positive = false;
        assert!(rewrite_memberships(&lowered, &rewrite, &wrong, &live()).is_err());
        let mut wrong = system.memberships.clone();
        wrong[1].expr = RegExpr::None;
        assert!(rewrite_memberships(&lowered, &rewrite, &wrong, &live()).is_err());
        assert!(
            rewrite_memberships(&lowered, &rewrite, &system.memberships[..1], &live()).is_err()
        );
        let mut wrong = rewrite.clone();
        wrong.chain.reverse();
        assert!(rewrite_memberships(&lowered, &wrong, &system.memberships, &live()).is_err());
        let mut wrong = rewrite.clone();
        wrong.pin = 3;
        assert!(rewrite_memberships(&lowered, &wrong, &system.memberships, &live()).is_err());
        let wrong =
            lower_script(&source.replace("str.replace_all", "str.replace"), &live()).unwrap();
        assert!(rewrite_memberships(&wrong, &rewrite, &system.memberships, &live()).is_err());
    }

    #[test]
    fn letter_inverse_binding_composes_maps_and_handles_empty_images() {
        use crate::engine::strings::binding::rewrite_memberships;
        use crate::engine::strings::stab_letter_cert::{derive, LetterRewrite};
        for (first, second, target) in [
            ("a", "b", "ccc"),
            ("a", "a", "bbb"),
            ("a", "b", "aaa"),
            ("a", "b", ""),
            ("b", "b", "ccc"),
        ] {
            let source = format!(
                "(declare-const y String)(declare-const y1 String)(declare-const x String)
                 (assert (= y1 (str.replace_all y \"{first}\" \"b\")))
                 (assert (= x (str.replace_all y1 \"{second}\" \"c\")))
                 (assert (= x \"{target}\"))(assert (str.contains y \"u\"))(check-sat)"
            );
            let lowered = lower_script(&source, &live()).unwrap();
            let rewrite = LetterRewrite {
                source: 0,
                chain: vec![0, 1],
                pin: 2,
                containment: 3,
                needle_pin: None,
            };
            let system = derive(&lowered.declarations, &lowered.assertions, &rewrite).unwrap();
            assert!(
                rewrite_memberships(&lowered, &rewrite, &system.memberships, &live()).is_ok(),
                "{source}"
            );
        }
    }
    #[test]
    fn checked_memberships_reject_an_unbound_variable_compaction() {
        use crate::engine::strings::binding::checked_rewrite;
        use crate::engine::strings::stab::{decide_system, Answer};
        let source = "(declare-const x String)(declare-const y String)
            (assert (str.in_re x (str.to_re \"a\")))
            (assert (str.in_re y (str.to_re \"b\")))(check-sat)";
        let lowered = lower_script(source, &live()).unwrap();
        let Problem::Equations(mut system) =
            crate::engine::strings::stab_reader::problem_of(&lowered).unwrap()
        else {
            panic!()
        };
        system.memberships[1].var = 0;
        let Answer::Unsat {
            membership_certificate: Some(checked),
            ..
        } = decide_system(&system, crate::engine::nfa::NfaBudget::unbounded(), &live()).unwrap()
        else {
            panic!("expected a checked empty intersection")
        };
        assert!(checked_rewrite(&lowered, &checked, &live()).is_err());
        let same_variable =
            lower_script(&source.replace("str.in_re y", "str.in_re x"), &live()).unwrap();
        assert!(checked_rewrite(&same_variable, &checked, &live()).is_ok());
        let renamed_variable =
            lower_script(&source.replace("str.in_re x", "str.in_re y"), &live()).unwrap();
        assert!(checked_rewrite(&renamed_variable, &checked, &live()).is_ok());
        for relation in ["(= x y)", "(and (= x z) (= y z) (= z x))"] {
            let aliased = lower_script(
                &source.replace(
                    "(check-sat)",
                    &format!("(declare-const z String)(assert {relation})(check-sat)"),
                ),
                &live(),
            )
            .unwrap();
            assert!(checked_rewrite(&aliased, &checked, &live()).is_ok());
        }
        for relation in ["(not (= x y))", "(or (= x y) true)", "(= x z)"] {
            let unbound = lower_script(
                &source.replace(
                    "(check-sat)",
                    &format!("(declare-const z Bool)(assert {relation})(check-sat)"),
                ),
                &live(),
            )
            .unwrap();
            assert!(checked_rewrite(&unbound, &checked, &live()).is_err());
        }
    }
}

mod reglan_cases {
    use crate::check_control::CheckControl;
    use crate::engine::strings::driver::{decide_script, ScriptAnswer};
    use crate::engine::strings::form::Form;
    use crate::engine::strings::reglan::{reduce, verify};
    use crate::query::CheckLimits;
    use std::rc::Rc;

    fn answer(body: &str) -> ScriptAnswer {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        decide_script(&format!("(set-logic QF_SLIA){body}(check-sat)"), &control).unwrap()
    }

    fn sat(body: &str) {
        assert_ne!(answer(body), ScriptAnswer::Unsat, "{body}");
    }

    fn unsat(body: &str) {
        assert_eq!(answer(body), ScriptAnswer::Unsat, "{body}");
    }

    #[test]
    fn definitions_and_ground_relations_publish_checked_answers() {
        unsat(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a")))(assert (not (str.in_re "a" R)))"#,
        );
        unsat(r#"(assert (= re.none (str.to_re "a")))"#);
        assert_eq!(
            answer(
                r#"(declare-const R RegLan)(assert (= R (str.to_re "a")))(assert (str.in_re "a" R))"#
            ),
            ScriptAnswer::Sat
        );
        assert_eq!(
            answer(r#"(assert (= re.none (re.inter (str.to_re "a") (str.to_re "b"))))"#),
            ScriptAnswer::Sat
        );
    }

    #[test]
    fn full_alphabet_and_reordered_union_remain_satisfiable() {
        sat(r#"(assert (= re.allchar (re.range "\u{0}" "\u{2ffff}")))"#);
        sat(
            r#"(assert (= (re.union (str.to_re "a") (str.to_re "b")) (re.union (str.to_re "b") (str.to_re "a"))))"#,
        );
    }

    #[test]
    fn proper_subset_disequalities_need_both_differences() {
        for (left, right) in [
            (
                r#"(str.to_re "a")"#,
                r#"(re.union (str.to_re "a") (str.to_re "b"))"#,
            ),
            (
                r#"(re.union (str.to_re "a") (str.to_re "b"))"#,
                r#"(str.to_re "a")"#,
            ),
        ] {
            sat(&format!("(assert (distinct {left} {right}))"));
        }
    }

    #[test]
    fn lexical_escape_capture_and_shadowing_preserve_models() {
        for body in [
            r#"(declare-const R RegLan)(declare-const y String)(assert (= y "b"))(assert (let ((y "a")) (= R (str.to_re y))))(assert (str.in_re "a" R))"#,
            r#"(declare-const R RegLan)(declare-const x String)(assert (= R (str.to_re x)))(assert (= x "a"))(assert (let ((x "b")) (not (str.in_re x R))))"#,
            r#"(declare-const R RegLan)(assert (= R (str.to_re "b")))(assert (let ((R (str.to_re "a"))) (str.in_re "a" R)))"#,
        ] {
            sat(body);
        }
    }

    #[test]
    fn only_positive_equalities_supply_definitions_and_pins() {
        for body in [
            r#"(assert (not (= R (str.to_re "a"))))(assert (str.in_re "b" R))"#,
            r#"(assert (distinct R (str.to_re "a")))(assert (str.in_re "b" R))"#,
            r#"(assert (=> false (= R (str.to_re "a"))))(assert (str.in_re "b" R))"#,
            r#"(assert (ite false (= R (str.to_re "a")) true))(assert (str.in_re "b" R))"#,
            r#"(declare-const x String)(assert (or (= x "a") (= x "b")))(assert (= R (str.to_re x)))(assert (str.in_re "b" R))"#,
        ] {
            sat(&format!("(declare-const R RegLan){body}"));
        }
    }

    #[test]
    fn undefined_languages_and_boolean_conditions_never_get_defaults() {
        for body in [
            r#"(declare-const T RegLan)(assert (= R (re.++ (str.to_re "a") T)))(assert (str.in_re "ab" R))"#,
            r#"(assert (str.in_re "a" R))(assert (not (str.in_re "b" R)))"#,
            r#"(declare-const b Bool)(assert (= R (ite b (str.to_re "a") (str.to_re "b"))))(assert (str.in_re "b" R))"#,
        ] {
            sat(&format!("(declare-const R RegLan){body}"));
        }
    }

    #[test]
    fn multiple_definitions_are_constraints_and_transitive_cycles_refuse() {
        unsat(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a")))(assert (= R (str.to_re "b")))"#,
        );
        sat(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a")))(assert (= R (re.union (str.to_re "a") re.none)))"#,
        );
        for suffix in ["(assert (not (= R re.none)))", "(assert (= R re.none))"] {
            let body = format!(
                r#"(declare-const R RegLan)(declare-const T RegLan)(assert (= R (re.++ (str.to_re "a") T)))(assert (= T (re.++ (str.to_re "b") R))){suffix}"#
            );
            assert!(matches!(answer(&body), ScriptAnswer::Unknown(_)), "{body}");
        }
    }

    #[test]
    fn mixed_sort_declarations_bind_by_name() {
        sat(
            r#"(declare-const R RegLan)(declare-const x String)(declare-const y String)(assert (= R (str.to_re "a")))(assert (str.in_re x R))(assert (not (str.in_re y R)))"#,
        );
        unsat(
            r#"(declare-const R RegLan)(declare-const x String)(declare-const y String)(assert (= R (str.to_re "a")))(assert (str.in_re x R))(assert (= x y))(assert (not (str.in_re y R)))"#,
        );
    }

    #[test]
    fn malformed_ranges_denote_empty_languages() {
        for range in [
            r#"(re.range "ab" "c")"#,
            r#"(re.range "" "a")"#,
            r#"(re.range "b" "a")"#,
        ] {
            sat(&format!("(assert (= {range} re.none))"));
            unsat(&format!("(assert (distinct {range} re.none))"));
        }
    }

    #[test]
    fn surrogates_and_out_of_range_escape_text_keep_their_meaning() {
        let range = r#"(re.range "\u{d7ff}" "\u{e000}")"#;
        let ends = r#"(re.union (str.to_re "\u{d7ff}") (str.to_re "\u{e000}"))"#;
        sat(&format!("(assert (distinct {range} {ends}))"));
        unsat(&format!("(assert (= {range} {ends}))"));
        unsat(
            r#"(declare-const R RegLan)(assert (= R re.allchar))(assert (str.in_re "\u{30000}" R))"#,
        );
        sat(
            r#"(declare-const R RegLan)(assert (= R re.allchar))(assert (not (str.in_re "\u{30000}" R)))"#,
        );
    }

    #[test]
    fn zero_repetitions_and_difference_folds_keep_their_languages() {
        for regex in [
            "((_ re.^ 0) re.none)",
            "((_ re.loop 0 0) re.none)",
            "(re.* re.none)",
        ] {
            sat(&format!(r#"(assert (= {regex} (str.to_re "")))"#));
            unsat(&format!(r#"(assert (distinct {regex} (str.to_re "")))"#));
        }
        sat("(assert (= (re.+ re.none) re.none))");
        unsat("(assert (distinct (re.+ re.none) re.none))");
        let folded = r#"(re.diff (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "a") (str.to_re "b"))"#;
        sat(&format!("(assert (= {folded} re.none))"));
        unsat(&format!("(assert (distinct {folded} re.none))"));
    }

    #[test]
    fn nary_equations_keep_every_operand() {
        unsat(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a") (str.to_re "a") (str.to_re "b")))"#,
        );
        sat(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a") (str.to_re "a") (str.to_re "a")))"#,
        );
    }

    #[test]
    fn declaration_symbols_do_not_turn_into_builtin_languages() {
        sat(
            r#"(declare-const |re.none| String)(declare-const |re.all| String)(assert (= re.none re.all))"#,
        );
    }

    #[test]
    fn string_pins_lift_the_reduced_model_by_name() {
        assert_eq!(
            answer(
                r#"(declare-const R RegLan)(declare-const x String)(assert (= R (str.to_re x)))(assert (= x "a"))(assert (str.in_re "a" R))"#
            ),
            ScriptAnswer::Sat
        );
    }

    #[test]
    fn reduction_binding_rejects_changed_maps_roots_and_declarations() {
        let control = CheckControl::new(&CheckLimits::default());
        let source = crate::engine::strings::script::lower_script(r#"(declare-const R RegLan)(declare-const x String)(declare-const y String)(assert (= R (str.to_re "a")))(assert (str.in_re x R))"#, &control).unwrap();
        let reduced = reduce(&source, &control).unwrap().unwrap();
        assert!(verify(&reduced, &control).is_ok());
        let mut changed = reduced.clone();
        changed
            .reglan
            .as_mut()
            .unwrap()
            .values
            .insert("R".into(), Form::Sym("re.all".into()));
        assert!(verify(&changed, &control).is_err());
        let mut changed = reduced.clone();
        changed.assertions.clear();
        assert!(verify(&changed, &control).is_err());
        let mut changed = reduced.clone();
        changed.declarations.swap(0, 1);
        assert!(verify(&changed, &control).is_err());
    }

    #[test]
    fn a_second_reduction_cannot_replace_the_source_receipt() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let source = crate::engine::strings::script::lower_script(
            r#"(declare-const R RegLan)(assert (= R (str.to_re "a")))(assert (str.in_re "a" R))"#,
            &control,
        )
        .unwrap();
        let mut reduced = reduce(&source, &control).unwrap().unwrap();
        let forged = crate::engine::strings::script::lower_script(
            r#"(assert (= re.none (str.to_re "a")))"#,
            &control,
        )
        .unwrap();
        reduced.assertions = forged.assertions;
        reduced.originals.as_mut().unwrap().assertions = reduced.assertions.clone();
        assert!(matches!(
            crate::engine::strings::driver::decide_lowered(&reduced, &control).unwrap(),
            ScriptAnswer::Unknown(_)
        ));
    }
}
#[test]
fn acyclic_regular_language_aliases_preserve_all_equations() {
    let control = live();
    let declarations = r#"(declare-const R RegLan)(declare-const T RegLan)(assert (= R (str.to_re "a")))(assert (= T R))"#;
    assert_eq!(
        decide_script(
            &format!(r#"{declarations}(assert (not (str.in_re "a" T)))"#),
            &control
        )
        .unwrap(),
        ScriptAnswer::Unsat
    );
    assert_eq!(
        decide_script(
            &format!(r#"{declarations}(assert (str.in_re "a" T))"#),
            &control
        )
        .unwrap(),
        ScriptAnswer::Sat
    );
}

#[test]
fn equal_length_regex_candidates_can_use_distinct_words() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (str.in_re x (re.* (re.++ (re.* (str.to_re "bbbb")) (str.to_re "aaaa")))))
        (assert (str.in_re y (re.* (re.++ (re.* (str.to_re "bbbb")) (str.to_re "aaaa")))))
        (assert (= 28 (str.len x)))(assert (= (str.len x) (str.len y)))
        (assert (not (= x y)))"#;
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    PLANTED.with(|flag| flag.set(true));
    assert_ne!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    PLANTED.with(|flag| flag.set(false));
}
