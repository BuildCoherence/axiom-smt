use super::judge;
use crate::reader::{FormReader, ReadOutcome};

fn judged(source: &str, model: &str) -> Result<(), String> {
    let mut reader = FormReader::new("prefix judge test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    judge(&forms.iter().collect::<Vec<_>>(), model)
}

fn case(width: u32, upper: u64, excluded: &[u64], reverse: bool, expected: bool) {
    let mut declarations = format!("(declare-const t (_ BitVec {width}))");
    let mut model = format!("((define-fun t () (_ BitVec {width}) (_ bv{upper} {width}))");
    let mut conjuncts = if reverse {
        "(bvugt t x)"
    } else {
        "(bvult x t)"
    }
    .to_string();
    for (i, value) in excluded.iter().enumerate() {
        declarations.push_str(&format!("(declare-const a{i} (_ BitVec {width}))"));
        model.push_str(&format!(
            "(define-fun a{i} () (_ BitVec {width}) (_ bv{value} {width}))"
        ));
        conjuncts.push_str(&if reverse {
            format!("(not (= a{i} x))")
        } else {
            format!("(not (= x a{i}))")
        });
    }
    model.push(')');
    let expression = format!("(exists ((x (_ BitVec {width}))) (and {conjuncts} true))");
    for negate in [false, true] {
        let body = if negate {
            format!("(not {expression})")
        } else {
            expression.clone()
        };
        let result = judged(&format!("{declarations}(assert {body})"), &model);
        assert_eq!(result.is_ok(), expected != negate,
            "width={width}, upper={upper}, excluded={excluded:?}, reverse={reverse}, negate={negate}: {result:?}");
    }
}

#[test]
fn prefix_exists_exhaustive_small_domains_and_negations() {
    for width in 1..=3 {
        let domain = 1u64 << width;
        for upper in 0..domain {
            for count in 0..=3u32 {
                for encoding in 0..domain.pow(count) {
                    let mut digits = encoding;
                    let excluded: Vec<_> = (0..count)
                        .map(|_| {
                            let digit = digits % domain;
                            digits /= domain;
                            digit
                        })
                        .collect();
                    let expected = (0..domain).any(|x| x < upper && !excluded.contains(&x));
                    case(width, upper, &excluded, false, expected);
                }
            }
            for excluded in 0..domain {
                let expected = (0..domain).any(|x| x < upper && x != excluded);
                case(width, upper, &[excluded], true, expected);
            }
        }
    }
}

#[test]
fn prefix_exists_full_width_boundaries_and_distinct_exclusions() {
    for (upper, excluded, expected) in [
        (0, vec![], false),
        (0, vec![0, 1, u64::MAX], false),
        (1, vec![0], false),
        (1, vec![1, 2, 3], true),
        (2, vec![0, 0, 1], false),
        (3, vec![0, 0, 1], true),
        (3, vec![0, 1, 2], false),
        (4, vec![0, 1, 2], true),
        (u64::MAX, vec![0, 1, u64::MAX], true),
    ] {
        case(64, upper, &excluded, false, expected);
        case(64, upper, &excluded, true, expected);
    }
}

#[test]
fn prefix_exists_ground_expressions_and_false_guards_are_evaluated() {
    let declarations = "(declare-const t (_ BitVec 2))(declare-const a (_ BitVec 2))";
    let model = "((define-fun t () (_ BitVec 2) #b11)(define-fun a () (_ BitVec 2) #b00))";
    let expression =
        "(exists ((x (_ BitVec 2))) (and (bvult x (bvand t #b11)) (not (= x a)) (= a #b00)))";
    assert!(judged(&format!("{declarations}(assert {expression})"), model).is_ok());
    let false_guard = expression.replace("(= a #b00)", "(= a #b01)");
    assert!(judged(&format!("{declarations}(assert {false_guard})"), model).is_err());
    assert!(judged(
        &format!("{declarations}(assert (not {false_guard}))"),
        model
    )
    .is_ok());
}

#[test]
fn prefix_exists_unsupported_binder_uses_fail_closed() {
    let declarations = "(declare-const t (_ BitVec 2))(declare-const a (_ BitVec 2))";
    let model = "((define-fun t () (_ BitVec 2) #b11)(define-fun a () (_ BitVec 2) #b00))";
    for body in [
        "(and (bvslt x t) (not (= x a)))",
        "(and (bvult (bvadd x #b01) t) (not (= x a)))",
        "(and (bvult x t) (bvult x a))",
        "(let ((b t)) (and (bvult x b) (not (= x a))))",
        "(and (bvult x t) (exists ((y (_ BitVec 2))) (= y x)))",
    ] {
        let expression = format!("(exists ((x (_ BitVec 2))) {body})");
        assert!(judged(&format!("{declarations}(assert {expression})"), model).is_err());
        assert!(judged(&format!("{declarations}(assert (not {expression}))"), model).is_err());
    }
}

#[test]
fn prefix_exists_checks_all_types_even_under_false_guard() {
    let declarations = "(declare-const t (_ BitVec 2))(declare-const a (_ BitVec 1))";
    let model = "((define-fun t () (_ BitVec 2) #b11)(define-fun a () (_ BitVec 1) #b0))";
    for guard in ["true", "false", "#b0"] {
        let expression =
            format!("(exists ((x (_ BitVec 2))) (and (bvult x t) (not (= x a)) {guard}))");
        assert!(judged(&format!("{declarations}(assert {expression})"), model).is_err());
        assert!(judged(&format!("{declarations}(assert (not {expression}))"), model).is_err());
    }
}

#[test]
fn prefix_exists_does_not_interpret_shadowed_operators() {
    let source = "(define-fun bvult ((l (_ BitVec 2)) (r (_ BitVec 2))) Bool false)(assert (exists ((x (_ BitVec 2))) (and (bvult x #b11) true)))";
    assert!(judged(source, "()").is_err());
}

#[test]
fn bit_vector_store_exists_keeps_its_original_judge_path() {
    let source = "(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))(declare-const b (Array (_ BitVec 2) (_ BitVec 2)))(assert (exists ((x (_ BitVec 2))) (= a (store b #b00 x))))";
    let good = "((define-fun a () (Array (_ BitVec 2) (_ BitVec 2)) ((as const (Array (_ BitVec 2) (_ BitVec 2))) #b01))(define-fun b () (Array (_ BitVec 2) (_ BitVec 2)) ((as const (Array (_ BitVec 2) (_ BitVec 2))) #b01)))";
    let bad = "((define-fun a () (Array (_ BitVec 2) (_ BitVec 2)) (store ((as const (Array (_ BitVec 2) (_ BitVec 2))) #b01) #b01 #b10))(define-fun b () (Array (_ BitVec 2) (_ BitVec 2)) ((as const (Array (_ BitVec 2) (_ BitVec 2))) #b01)))";
    assert!(judged(source, good).is_ok());
    assert!(judged(source, bad).is_err());
}
