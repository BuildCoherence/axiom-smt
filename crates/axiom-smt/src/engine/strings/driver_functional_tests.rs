use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;
use std::time::Duration;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn source() -> String {
    "(declare-const x String)(declare-const y String)(declare-const i Int)\
     (define-fun f ((s String) (t String)) Bool\
       (or (and (= s \"\") (= t \"\"))\
           (and (not (= s \"\")) (not (= t \"\"))\
                (= t (str.replace_all s \"a\" \"bb\")))))\
     (assert (f x y))(assert (not (= (str.len x) (str.len y))))"
        .into()
}

fn word(text: &str) -> ConstantValue {
    ConstantValue::Word(
        text.chars()
            .map(|c| CodePoint::new(u32::from(c)).unwrap())
            .collect(),
    )
}

fn eval(text: &str) -> Option<ConstantValue> {
    let expressions = read_forms(text).unwrap();
    let form = to_form(&expressions[0], text).unwrap();
    value(&form, &FxHashMap::default(), &[], &live(), 0)
}

#[test]
fn guarded_decompositions_share_one_checked_word() {
    let text = r#"
        (declare-const root String)(declare-const enabled Bool)
        (declare-const prefix String)(declare-const suffix String)
        (declare-const left String)(declare-const right String)
        (declare-const a String)(declare-const b String)
        (assert (ite enabled (and (= a "ab") (= "yz" b)
            (= left (str.++ prefix a)) (= root (str.++ left suffix))
            (= root (str.++ a right)) (= (str.len right) 2) (= right b))
            false))
    "#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(arrangement::recover(&lowered, &live()), Some(Recovery::Sat));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    let missing = format!(
        r#"{text}(declare-const found Bool)(declare-const offset Int)
            (assert (ite found (= offset 2) (= offset (- 1))))
            (assert (< offset 0))"#
    );
    let lowered = lowered_text(&missing).unwrap();
    assert_eq!(arrangement::recover(&lowered, &live()), Some(Recovery::Sat));
    for extra in ["(assert (not enabled))", "(assert (= (str.len root) 5))"] {
        let lowered = lowered_text(&format!("{text}{extra}")).unwrap();
        assert_ne!(arrangement::recover(&lowered, &live()), Some(Recovery::Sat));
    }
}

#[test]
fn shared_input_preserves_derived_words_through_aliases() {
    let text = r#"
        (declare-const input String)(declare-const first String)(declare-const second String)
        (declare-const enabled Bool)(declare-const copy String)(declare-const leaf String)
        (declare-const derived String)(declare-const alias String)(declare-const result String)
        (assert (= (str.++ "abc" input) first))(assert (= second (str.++ input "ef")))
        (assert (ite enabled (and (= copy "abc") (= first copy)) false))
        (assert (= derived (str.++ leaf second)))(assert (= alias derived))
        (assert (= result (str.++ alias "!")))
        (assert (= (str.len result) 3))
    "#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(arrangement::recover(&lowered, &live()), Some(Recovery::Sat));
    let conflict = lowered_text(&format!("{text}(assert (= (str.len alias) 1))")).unwrap();
    assert_ne!(
        arrangement::recover(&conflict, &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn prefix_hints_can_skip_several_absent_markers() {
    let text = r#"
        (declare-const root String)(declare-const a String)(declare-const b String)
        (declare-const c String)(declare-const d String)(declare-const m String)
        (declare-const n String)(declare-const p String)(declare-const r String)
        (declare-const e Bool)(declare-const f Bool)(declare-const g Bool)(declare-const h Bool)
        (assert (ite e (and (= a "aa1") (= root (str.++ a p))) false))
        (assert (ite f (and (= b "bb2") (= root (str.++ r b))) false))
        (assert (ite g (= c "cc3") true))(assert (not g))
        (assert (ite h (= d "dd4") true))(assert (not h))
        (assert (= m (str.++ "aa" b)))(assert (= n (str.++ "bb" a)))
    "#;
    let lowered = lowered_text(text).unwrap();
    assert_eq!(arrangement::recover(&lowered, &live()), Some(Recovery::Sat));
    let conflict = lowered_text(&format!("{text}(assert (= (str.len root) 5))")).unwrap();
    assert_ne!(
        arrangement::recover(&conflict, &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn guarded_functional_models_reach_the_public_answer() {
    let text = source();
    let lowered = lowered_text(&text).unwrap();
    assert_eq!(recover(&lowered, &live()), Some(Recovery::Sat));
    assert_eq!(decide_script(&text, &live()).unwrap(), ScriptAnswer::Sat);
}

#[test]
fn source_words_and_individual_inputs_supply_checked_candidates() {
    for assertions in [
        "(assert (str.in_re x (str.to_re \"aa\")))",
        "(assert (not (= x z)))(assert (= (str.len z) 0))",
    ] {
        let text = format!(
            "(declare-const x String)(declare-const y String)(declare-const z String)\
             (assert (= y (str.replace_all x \"aa\" \"b\")))\
             (assert (not (= (str.len x) (str.len y)))){assertions}"
        );
        assert_eq!(
            recover(&lowered_text(&text).unwrap(), &live()),
            Some(Recovery::Sat)
        );
    }
}

#[test]
fn functional_values_use_the_concrete_word_kernels() {
    for (term, expected) in [
        ("(str.replace_all \"aaa\" \"aa\" \"b\")", word("ba")),
        ("(str.replace_all \"a\" \"a\" \"aa\")", word("aa")),
        ("(str.replace_all \"a\" \"\" \"b\")", word("a")),
        ("(str.at \"ab\" 1)", word("b")),
        ("(str.at \"ab\" (- 1))", word("")),
        ("(str.from_code 955)", word("λ")),
        ("(str.from_code (- 1))", word("")),
        ("(str.from_code 999999999999999999999999)", word("")),
        ("(str.++ \"a\" (str.from_code 955) \"b\")", word("aλb")),
        (
            "(str.len (str.from_code 128512))",
            ConstantValue::Int(1.into()),
        ),
        ("(not (and true false))", ConstantValue::Bool(true)),
        ("(or false true)", ConstantValue::Bool(true)),
        ("(= 1 (str.len \"\\u{3bb}\"))", ConstantValue::Bool(true)),
        ("(distinct \"a\" \"b\")", ConstantValue::Bool(true)),
    ] {
        assert_eq!(eval(term), Some(expected), "{term}");
    }
    for term in [
        "missing",
        "(str.at 1 0)",
        "(str.from_code \"a\")",
        "(unknown 0)",
    ] {
        assert_eq!(eval(term), None, "{term}");
    }
    assert_eq!(eval("(or true missing)"), Some(ConstantValue::Bool(true)));
    assert_eq!(
        eval("(and false missing)"),
        Some(ConstantValue::Bool(false))
    );
    assert_eq!(eval("(or false missing)"), None);
    assert_eq!(eval("(and true missing)"), None);
    assert_eq!(
        eval(&format!(
            "(str.from_code {})",
            "1".repeat(NUMERAL_DIGITS + 1)
        )),
        None
    );
}

#[test]
fn bounded_seed_sets_keep_empty_and_low_codepoint_witnesses() {
    let mut text = String::from(
        "(declare-const x String)(declare-const y String)\
         (assert (= y (str.replace_all x (str.from_code 0) \"aa\")))\
         (assert (not (= (str.len x) (str.len y))))",
    );
    for i in 1..100 {
        text.push_str(&format!(
            "(assert (= (str.from_code {i}) (str.from_code {i})))"
        ));
    }
    assert_eq!(
        recover(&lowered_text(&text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn dependency_order_retains_literal_pins_and_unicode_values() {
    let text = "(declare-const x String)(declare-const y String)(declare-const z String)\
        (declare-const i Int)(declare-const b Bool)\
        (assert (= z (str.at y i)))(assert (= i 1))(assert (= b true))\
        (assert (= y (str.replace_all x \"a\" (str.++ \"b\" \"b\"))))\
        (assert (= x \"\\u{3bb}a\"))(assert (= z \"b\"))";
    assert_eq!(
        recover(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
}

#[test]
fn only_compatible_guarded_branches_supply_values() {
    for pin in [
        "(assert (= x \"\"))(assert (= y \"\"))",
        "(assert (= x \"a\"))(assert (= y \"bb\"))",
    ] {
        let text = source().replace("(assert (not (= (str.len x) (str.len y))))", pin);
        assert_eq!(
            recover(&lowered_text(&text).unwrap(), &live()),
            Some(Recovery::Sat)
        );
    }
    let text = source() + "(assert (= x \"a\"))(assert (= y \"\"))";
    assert_eq!(recover(&lowered_text(&text).unwrap(), &live()), None);
}

#[test]
fn original_assertions_veto_inconsistent_and_planted_models() {
    let text = source() + "(assert false)";
    assert_eq!(recover(&lowered_text(&text).unwrap(), &live()), None);
    let previous = PLANTED.with(|p| p.replace(true));
    let result = recover(&lowered_text(&source()).unwrap(), &live());
    PLANTED.with(|p| p.set(previous));
    assert_eq!(result, None);
}

#[test]
fn cyclic_definitions_remain_bounded_candidate_proposals() {
    let source = "(declare-const x String)(declare-const y String)\
        (assert (= x (str.replace_all y \"a\" \"b\")))\
        (assert (= y (str.replace_all x \"b\" \"a\")))";
    assert_eq!(
        recover(&lowered_text(source).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    assert_eq!(
        recover(
            &lowered_text(&(source.to_owned() + "(assert (distinct x y))")).unwrap(),
            &live()
        ),
        None
    );
}

#[test]
fn candidate_size_limits_leave_the_parent_control_live() {
    let mut lowered = lowered_text(&source()).unwrap();
    let parent = live();
    let declaration = lowered.declarations[0].clone();
    lowered.declarations.resize(VARIABLES + 1, declaration);
    assert_eq!(recover(&lowered, &parent), None);
    let mut lowered = lowered_text(&source()).unwrap();
    lowered.assertions = vec![Form::Sym("true".into()); NODES + 1];
    assert_eq!(recover(&lowered, &parent), None);
    assert_eq!(parent.poll(), Ok(()));
    let form = Form::Str(vec![CodePoint::new(97).unwrap(); WORD_LENGTH + 1]);
    assert_eq!(value(&form, &FxHashMap::default(), &[], &parent, 0), None);
    assert_eq!(
        value(
            &Form::Sym("true".into()),
            &FxHashMap::default(),
            &[],
            &parent,
            DEPTH + 1
        ),
        None
    );
    assert_eq!(
        assign(
            &Form::Sym("true".into()),
            &FxHashMap::default(),
            &mut [],
            &parent,
            DEPTH + 1
        ),
        None
    );
}

#[test]
fn private_exhaustion_declines_and_caller_timeout_propagates() {
    let mut text = format!(
        "(declare-const x String)(assert (= x \"{}\"))",
        "a".repeat(WORD_LENGTH)
    );
    for i in 0..80 {
        text.push_str(&format!(
            "(declare-const y{i} String)(assert (= y{i} (str.replace_all x \"q\" \"q\")))"
        ));
    }
    let lowered = lowered_text(&text).unwrap();
    let parent = live();
    assert_eq!(recover(&lowered, &parent), None);
    assert_eq!(parent.poll(), Ok(()));
    let stopped = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        },
        || Duration::from_nanos(1),
    ));
    assert_eq!(
        recover(&lowered, &stopped),
        Some(Recovery::Stopped(StopReason::TimedOut))
    );
}

#[test]
fn unsupported_sorts_and_queries_without_replacements_decline() {
    let lowered = lowered_text("(declare-const x String)(assert (= x \"a\"))").unwrap();
    assert_eq!(recover(&lowered, &live()), None);
    let mut lowered = lowered_text(&source()).unwrap();
    lowered.declarations[0].sort = Form::Sym("Other".into());
    assert_eq!(recover(&lowered, &live()), None);
}

#[test]
fn bounded_equation_candidates_are_independently_judged() {
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= (str.++ x "cbba" y) (str.++ y "abbc" x)))"#;
    assert_eq!(
        propose(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Sat);
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= (str.++ x "a" y) (str.++ x "b" y)))"#;
    assert_eq!(propose(&lowered_text(text).unwrap(), &live()), None);
    PLANTED.with(|flag| flag.set(true));
    let text = r#"(declare-const x String)(declare-const y String)
        (assert (= (str.++ x "cbba" y) (str.++ y "abbc" x)))"#;
    assert_eq!(propose(&lowered_text(text).unwrap(), &live()), None);
    PLANTED.with(|flag| flag.set(false));
}

#[test]
fn functional_candidates_propagate_required_boolean_guards() {
    let text = r#"(declare-const x String)(declare-const y String)(declare-const b Bool)
        (assert b)(assert (= b (and (= x "abcdefghijkl")
            (= y (str.replace x "q" "r")))))
        (assert (> (+ (str.len x) (str.len y)) 20))"#;
    assert_eq!(
        propose(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    let previous = PLANTED.with(|flag| flag.replace(true));
    assert_eq!(propose(&lowered_text(text).unwrap(), &live()), None);
    PLANTED.with(|flag| flag.set(previous));
}

#[test]
fn functional_candidates_split_around_fixed_middle_words() {
    let text = r#"(declare-const target String)(declare-const prefix String)(declare-const suffix String)
        (declare-const middle String)(declare-const b Bool)(assert b)
        (assert (= target "livescript:livescript:"))
        (assert (str.in_re middle (str.to_re "livescript:")))
        (assert (= target (str.++ prefix middle suffix)))"#;
    assert_eq!(
        propose(&lowered_text(text).unwrap(), &live()),
        Some(Recovery::Sat)
    );
    let previous = PLANTED.with(|flag| flag.replace(true));
    assert_eq!(propose(&lowered_text(text).unwrap(), &live()), None);
    PLANTED.with(|flag| flag.set(previous));
}
