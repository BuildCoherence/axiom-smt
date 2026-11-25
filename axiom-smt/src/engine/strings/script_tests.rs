//! The lowering front: commands, declarations, parallel `let`, and the
//! nesting, size and stop bounds.

use std::time::Duration;

use super::*;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn lower(text: &str) -> Result<Lowered, Declined> {
    lower_script(text, &live())
}

fn sym(name: &str) -> Form {
    Form::atom(name)
}

fn word(text: &str) -> Form {
    Form::Str(
        text.chars()
            .map(|c| CodePoint::new(u32::from(c)).unwrap())
            .collect(),
    )
}

fn list(items: Vec<Form>) -> Form {
    Form::List(items)
}

fn reader_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

const DECLS: &str =
    "(set-logic QF_S)(set-info :status sat)(declare-const x String)(declare-fun y () String)";

#[test]
fn string_definitions_expand_lexical_scopes() {
    let lowered = lower(&format!(
        "{DECLS}\
         (define-fun f ((p String)) String (let ((y \"inner\")) (str.++ p x y)))\
         (define-fun g ((q String)) String (f q))\
         (assert (let ((x \"caller\")) (= (g y) \"bainner\")))(check-sat)"
    ))
    .unwrap();
    assert_eq!(
        lowered.assertions,
        [list(vec![
            sym("="),
            list(vec![sym("str.++"), sym("y"), sym("x"), word("inner")]),
            word("bainner"),
        ])]
    );
    lowered
        .originals
        .as_ref()
        .unwrap()
        .matches(&lowered, &live())
        .unwrap();
}

#[test]
fn string_definitions_keep_numeric_names_distinct_from_literals() {
    let lowered = lower(
        "(define-fun |1| () Int 2)\
         (define-fun f ((|1| Int)) Int (+ |1| 1))\
         (assert (= (f |1|) 3))(assert (= |1| 2))(check-sat)",
    )
    .unwrap();
    assert_eq!(
        lowered.assertions[0],
        list(vec![
            sym("="),
            list(vec![sym("+"), Form::Num("2".into()), Form::Num("1".into())]),
            Form::Num("3".into()),
        ])
    );
    lowered
        .originals
        .as_ref()
        .unwrap()
        .matches(&lowered, &live())
        .unwrap();
}

#[test]
fn string_definitions_reject_invalid_signatures_and_calls() {
    for text in [
        "(define-fun f ((p String)) Int p)",
        "(define-fun f ((p String) (p String)) String p)",
        "(define-fun f ((p String)) String (f p))",
        "(define-fun f ((p String)) String (g p))(define-fun g ((q String)) String q)",
        "(define-fun f () String x)(declare-const x String)",
        "(define-fun f ((p Real)) Real p)",
        "(declare-const f String)(define-fun f () String \"a\")",
        "(define-fun f () String \"a\")(define-fun f () String \"b\")",
        "(define-fun f ((p String)) String p)(assert (= (f) \"a\"))",
        "(define-fun f ((p String)) String p)(assert (= (f 1) \"a\"))",
        "(define-fun |true| () Bool false)",
    ] {
        assert!(lower(&format!("{text}(check-sat)")).is_err(), "{text}");
    }
}

#[test]
fn string_definitions_binding_rejects_a_changed_expansion() {
    let mut lowered = lower(
        "(declare-const x String)(define-fun f ((p String)) String (str.++ p x))\
         (assert (= (f \"a\") \"ab\"))(check-sat)",
    )
    .unwrap();
    let originals = lowered.originals.clone().unwrap();
    lowered.assertions[0] = list(vec![sym("="), word("ab"), word("ab")]);
    assert!(originals.matches(&lowered, &live()).is_err());
}

#[test]
fn string_definitions_publish_checked_answers() {
    for (text, sat) in [
        (
            "(define-fun f ((p String)) Bool (= p \"a\"))(assert (f \"a\"))(check-sat)",
            true,
        ),
        (
            "(declare-const x String)\
             (assert (str.in_re x (re.inter (str.to_re \"a\") (str.to_re \"b\"))))(check-sat)",
            false,
        ),
        (
            "(declare-const x String)\
             (define-fun f ((p String)) Bool (str.in_re p (re.inter (str.to_re \"a\") (str.to_re \"b\"))))\
             (assert (f x))(check-sat)",
            false,
        ),
        (
            "(declare-const y String)(define-fun f () Bool (= y \"b\"))\
             (assert (= y \"b\"))(assert (let ((y \"wrong\")) f))(check-sat)",
            true,
        ),
        (
            "(declare-const x String)(define-fun single () RegLan (str.to_re \"a\"))\
             (define-fun identity ((r RegLan)) RegLan r)\
             (assert (str.in_re x (identity single)))(check-sat)",
            true,
        ),
        (
            "(define-fun next ((n Int)) Int (+ n 1))(define-fun identity ((b Bool)) Bool b)\
             (assert (identity (= (next 2) 3)))(check-sat)",
            true,
        ),
    ] {
        let control = std::rc::Rc::new(live());
        let result = super::super::driver::decide_script(text, &control).unwrap();
        assert!(
            matches!(
                (sat, &result),
                (true, super::super::driver::ScriptAnswer::Sat)
                    | (false, super::super::driver::ScriptAnswer::Unsat)
            ),
            "{text}: {result:?}"
        );
    }
}

#[test]
fn string_definitions_do_not_capture_a_callers_local_value() {
    let control = std::rc::Rc::new(live());
    let result = super::super::driver::decide_script(
        "(declare-const y String)(define-fun f () Bool (= y \"a\"))\
         (assert (= y \"b\"))(assert (let ((y \"a\")) f))(check-sat)",
        &control,
    )
    .unwrap();
    assert!(
        !matches!(result, super::super::driver::ScriptAnswer::Sat),
        "{result:?}"
    );
}

#[test]
fn string_depth_accepts_deep_parsed_assertions() {
    reader_stack(|| {
        let text = format!(
            "(assert {}true{})(check-sat)",
            "(not ".repeat(2600),
            ")".repeat(2600)
        );
        let control = std::rc::Rc::new(live());
        assert!(matches!(
            super::super::driver::decide_script(&text, &control).unwrap(),
            super::super::driver::ScriptAnswer::Sat
        ));
    });
}

#[test]
fn string_depth_accepts_deep_expanded_assertions() {
    reader_stack(|| {
        let wrap = |inner: String| format!("{}{inner}{}", "(not ".repeat(200), ")".repeat(200));
        let mut text = String::from("(assert (let ((t0 true)) ");
        for i in 1..=12 {
            text.push_str(&format!("(let ((t{i} {})) ", wrap(format!("t{}", i - 1))));
        }
        text.push_str("t12");
        text.push_str(&")".repeat(13));
        text.push_str(")(check-sat)");
        let control = std::rc::Rc::new(live());
        assert!(matches!(
            super::super::driver::decide_script(&text, &control).unwrap(),
            super::super::driver::ScriptAnswer::Sat
        ));
    });
}

#[test]
fn string_depth_stops_deep_parsed_assertions_and_binding() {
    reader_stack(|| {
        let text = format!(
            "(assert {}true{})(check-sat)",
            "(not ".repeat(2600),
            ")".repeat(2600)
        );
        let cancellation = crate::query::CancellationToken::new();
        cancellation.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        });
        assert!(matches!(
            lower_script(&text, &stopped),
            Err(Declined::Stopped(_))
        ));
        let lowered = lower(&text).unwrap();
        assert!(matches!(
            lowered
                .originals
                .as_ref()
                .unwrap()
                .matches(&lowered, &stopped),
            Err(Declined::Stopped(_))
        ));
    });
}

#[test]
fn string_depth_refuses_expansion_beyond_the_bound() {
    reader_stack(|| {
        let count = MAX_NESTING / 200 + 2;
        let mut text = String::from("(assert (let ((t0 true)) ");
        for i in 1..=count {
            text.push_str(&format!(
                "(let ((t{i} {}t{}{})) ",
                "(not ".repeat(200),
                i - 1,
                ")".repeat(200)
            ));
        }
        text.push_str(&format!("t{count}{})(check-sat)", ")".repeat(count + 1)));
        assert_eq!(
            lower(&text),
            Err(Declined::Outside(
                "an assertion past the nesting bound".into()
            ))
        );
    });
}

#[test]
fn declarations_and_assertions_are_kept_in_order() {
    let lowered = lower(&format!(
        "{DECLS}(assert (= x y))(assert (= y \"a\"))(check-sat)"
    ))
    .unwrap();
    assert_eq!(
        lowered
            .declarations
            .iter()
            .map(|d| d.name.as_str())
            .collect::<Vec<_>>(),
        ["x", "y"]
    );
    assert_eq!(
        lowered.assertions,
        [
            list(vec![sym("="), sym("x"), sym("y")]),
            list(vec![sym("="), sym("y"), word("a")])
        ]
    );
}

#[test]
fn let_binds_in_parallel() {
    let lowered = lower(&format!(
        "{DECLS}(assert (let ((x y) (y \"a\")) (= x y)))(check-sat)"
    ))
    .unwrap();
    assert_eq!(
        lowered.assertions,
        [list(vec![sym("="), sym("y"), word("a")])]
    );
}

#[test]
fn an_inner_let_shadows_an_outer_one() {
    let lowered = lower(&format!(
        "{DECLS}(assert (let ((z \"a\")) (let ((z (str.++ z z))) (= x z))))(check-sat)"
    ))
    .unwrap();
    assert_eq!(
        lowered.assertions,
        [list(vec![
            sym("="),
            sym("x"),
            list(vec![sym("str.++"), word("a"), word("a")])
        ])]
    );
}

#[test]
fn the_first_check_sat_ends_the_script() {
    let lowered = lower(&format!(
        "{DECLS}(assert (= x y))(check-sat)(assert (= x \"b\"))(push 1)"
    ))
    .unwrap();
    assert_eq!(lowered.assertions.len(), 1);
}

#[test]
fn every_other_command_is_outside() {
    for command in [
        "(push 1)",
        "(pop 1)",
        "(declare-sort S 0)",
        "(check-sat-assuming (p))",
        "(reset-assertions)",
        "(get-model)",
    ] {
        let declined = lower(&format!("{DECLS}{command}(assert (= x y))(check-sat)"));
        assert!(
            matches!(&declined, Err(Declined::Outside(reason)) if reason.contains("the command")),
            "{command}: {declined:?}"
        );
    }
}

#[test]
fn a_function_with_arguments_and_a_second_declaration_are_outside() {
    assert_eq!(
        lower("(declare-fun f (String) String)(check-sat)"),
        Err(Declined::Outside(
            "a declared function with arguments".into()
        ))
    );
    assert_eq!(
        lower("(declare-const x String)(declare-const x String)(check-sat)"),
        Err(Declined::Outside("a second declaration of x".into()))
    );
}

#[test]
fn a_quoted_symbol_is_the_plain_symbol() {
    let lowered = lower("(declare-const |x| String)(assert (= x \"a\"))(check-sat)").unwrap();
    assert_eq!(lowered.declarations[0].name, "x");
}

#[test]
fn binders_and_annotations_are_outside() {
    let declined = lower(&format!("{DECLS}(assert (! (= x y) :named a))(check-sat)"));
    assert!(
        matches!(declined, Err(Declined::Outside(_))),
        "{declined:?}"
    );
}

#[test]
fn a_form_past_the_nesting_bound_is_outside() {
    let deep = format!(
        "{DECLS}(assert (= x {}\"a\"{}))(check-sat)",
        "(str.++ \"a\" ".repeat(MAX_NESTING + 1),
        ")".repeat(MAX_NESTING + 1)
    );
    assert_eq!(
        reader_stack(move || lower(&deep)),
        Err(Declined::Outside("a form past the nesting bound".into()))
    );
}

#[test]
fn a_let_with_deep_expansion_is_admitted() {
    // Each binding wraps the previous one 200 deep: the source stays far
    // under the bound, the expanded assertion passes it.
    let wrap =
        |inner: String| format!("{}{inner}{}", "(str.++ \"a\" ".repeat(200), ")".repeat(200));
    let mut text = String::from(DECLS);
    text.push_str("(assert (let ((t0 x)) ");
    for i in 1..=12 {
        text.push_str(&format!("(let ((t{i} {})) ", wrap(format!("t{}", i - 1))));
    }
    text.push_str("(= y t12)");
    text.push_str(&")".repeat(13));
    text.push_str(")(check-sat)");
    assert!(reader_stack(move || lower(&text).is_ok()));
}

#[test]
fn a_let_expanded_past_the_size_bound_is_outside() {
    let mut text = String::from(DECLS);
    text.push_str("(assert (let ((t0 (str.++ x y))) ");
    for i in 1..=24 {
        text.push_str(&format!("(let ((t{i} (str.++ t{0} t{0}))) ", i - 1));
    }
    text.push_str("(= x t24)");
    text.push_str(&")".repeat(25));
    text.push_str(")(check-sat)");
    assert_eq!(
        lower(&text),
        Err(Declined::Outside(
            "let expansion past the size bound".into()
        ))
    );
}

#[test]
fn a_stopped_control_stops_the_lowering() {
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        },
        || Duration::from_millis(1),
    );
    let declined = lower_script(&format!("{DECLS}(assert (= x y))(check-sat)"), &control);
    assert!(
        matches!(declined, Err(Declined::Stopped(_))),
        "{declined:?}"
    );
}

#[test]
fn a_read_error_is_outside() {
    let declined = lower("(assert (= x \"a\")");
    assert!(
        matches!(declined, Err(Declined::Outside(_))),
        "{declined:?}"
    );
}

#[test]
fn a_let_binding_a_numeral_is_outside() {
    assert_eq!(
        lower(&format!("{DECLS}(assert (let ((1 x)) (= x y)))(check-sat)")),
        Err(Declined::Outside("a let binding a numeral".into()))
    );
}

#[test]
fn a_declaration_named_as_a_numeral_or_boolean_constant_is_outside() {
    for declaration in [
        "(declare-fun |true| () Bool)",
        "(declare-const |false| Bool)",
    ] {
        assert_eq!(
            lower(&format!("{declaration}(check-sat)")),
            Err(Declined::Outside(
                "a declaration of a numeral or Boolean constant name".into()
            )),
            "{declaration}"
        );
    }
}

#[test]
fn quoted_numeric_names_remain_distinct_from_numerals() {
    let lowered = lower("(declare-const |0| Int)(assert (distinct |0| 0))(check-sat)").unwrap();
    assert_eq!(lowered.declarations[0].name, "0");
    assert_eq!(
        lowered.assertions,
        [list(vec![
            sym("distinct"),
            Form::Sym("0".into()),
            Form::Num("0".into())
        ])]
    );
    let lowered = lower("(assert (let ((|1| 2)) (= |1| 1)))(check-sat)").unwrap();
    assert_eq!(
        lowered.assertions,
        [list(vec![sym("="), sym("2"), sym("1")])]
    );
}

#[test]
fn metadata_literals_do_not_change_term_admission() {
    for metadata in ["2.6", "#x01", "#b1"] {
        let lowered = lower(&format!(
            "(set-info :source {metadata}){DECLS}(assert (= x \"a\"))(check-sat)"
        ))
        .unwrap();
        assert_eq!(
            lowered.assertions,
            [list(vec![sym("="), sym("x"), word("a")])]
        );
    }
    assert!(lower("(|assert| false)(check-sat)").is_err());
}

/// A later binding's term reads the name in the scope outside the `let`,
/// not the earlier binding.
#[test]
fn a_binding_reads_the_outer_scope_not_an_earlier_binding() {
    let lowered = lower(&format!(
        "{DECLS}(assert (let ((x \"a\") (y x)) (= y x)))(check-sat)"
    ))
    .unwrap();
    assert_eq!(
        lowered.assertions,
        [list(vec![sym("="), sym("x"), word("a")])]
    );
}
