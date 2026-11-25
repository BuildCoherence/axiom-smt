use super::*;

fn real_parameters(names: &[&str]) -> Vec<(Arc<str>, RealSyntaxSort)> {
    names
        .iter()
        .map(|name| (Arc::from(*name), RealSyntaxSort::Real))
        .collect()
}
fn with_macro(
    logic: RealSyntaxLogic,
    name: &str,
    parameters: &[&str],
    body: &str,
) -> RealSyntaxEnvironment {
    let mut env = environment(logic);
    env.add_definition(
        Arc::from(name),
        real_parameters(parameters),
        RealSyntaxSort::Real,
        form(body),
    );
    env
}
fn first_operand_value(env: &RealSyntaxEnvironment, text: &str) -> Option<ExactRational> {
    let g = graph(env, text);
    g.nodes[g.nodes[g.root].children()[0]].constant()
}
fn rational(numerator: i64, denominator: i64) -> ExactRational {
    integer(numerator)
        .div(&integer(denominator))
        .expect("nonzero denominator")
}
fn linear_real_logics() -> [RealSyntaxLogic; 2] {
    [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfUflra]
}

#[test]
fn real_macro_uses_with_constant_arguments_carry_their_value() {
    for logic in linear_real_logics() {
        let mut env = with_macro(logic, "f", &["a"], "(* 2 a)");
        env.add_definition(
            Arc::from("g"),
            real_parameters(&["a"]),
            RealSyntaxSort::Real,
            form("(f (+ a 1))"),
        );
        assert_eq!(first_operand_value(&env, "(* (f 3) x)"), Some(integer(6)));
        assert_eq!(first_operand_value(&env, "(* (g 2) x)"), Some(integer(6)));
        assert_eq!(
            first_operand_value(&env, "(* (f (/ 1 4)) x)"),
            Some(rational(1, 2))
        );
        assert_eq!(first_operand_value(&env, "(+ (f x) 1)"), None);
    }
}
#[test]
fn real_parameter_products_are_checked_at_each_use() {
    for logic in linear_real_logics() {
        let env = with_macro(logic, "g", &["a", "b"], "(* a b)");
        graph(&env, "(+ (g 2 x) (g x 3))");
        assert_eq!(first_operand_value(&env, "(+ (g 2 3) x)"), Some(integer(6)));
        assert_eq!(
            failure(&env, "(g x y)"),
            RealSyntaxErrorKind::NotLinearProduct { operand: 1 }
        );
    }
}
#[test]
fn real_macro_divisors_are_checked_at_each_use() {
    for logic in linear_real_logics() {
        let env = with_macro(logic, "h", &["a"], "(/ 1 a)");
        assert_eq!(
            first_operand_value(&env, "(* (h 4) x)"),
            Some(rational(1, 4))
        );
        assert_eq!(failure(&env, "(h 0)"), RealSyntaxErrorKind::ZeroDivisor);
        assert_eq!(
            failure(&env, "(h x)"),
            RealSyntaxErrorKind::NotLinearDivisor
        );
    }
}
#[test]
fn a_constant_zero_divisor_in_a_macro_body_is_refused_at_its_use() {
    for logic in linear_real_logics() {
        let env = with_macro(logic, "k", &[], "(/ 1 0)");
        assert_eq!(failure(&env, "(+ k x)"), RealSyntaxErrorKind::ZeroDivisor);
    }
}
#[test]
fn named_capture_refusals_name_the_captured_binder() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        assert_eq!(
            failure(&environment(logic), "(let ((p 1)) (! (= p 1) :named n))"),
            RealSyntaxErrorKind::MalformedDefinition {
                name: Arc::from("p")
            }
        );
    }
}
#[test]
fn signature_refusals_outside_uf_name_the_declaration() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let mut env = environment(logic);
        env.add_symbol(
            Arc::from("f"),
            vec![logic.numeric_sort()],
            logic.numeric_sort(),
        );
        assert_eq!(
            failure(&env, "x"),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("f")
            }
        );
        let mut env = environment(logic);
        env.add_sort(Arc::from("S"));
        assert_eq!(
            failure(&env, "x"),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("S")
            }
        );
    }
}
#[test]
fn empty_lists_in_term_positions_are_non_symbol_head_errors() {
    for logic in [
        RealSyntaxLogic::QfLra,
        RealSyntaxLogic::QfUflra,
        RealSyntaxLogic::QfRdl,
        RealSyntaxLogic::QfLia,
        RealSyntaxLogic::QfIdl,
        RealSyntaxLogic::QfUflia,
        RealSyntaxLogic::QfUfidl,
    ] {
        let env = environment(logic);
        for text in ["()", "(+ () x)", "(not ())"] {
            assert_eq!(
                failure(&env, text),
                RealSyntaxErrorKind::NonSymbolHead,
                "{logic:?} {text}"
            );
        }
    }
}
#[test]
fn decimals_without_an_integer_part_are_malformed() {
    for text in [".5", ".", ""] {
        assert!(
            super::super::literals::exact_number(text).is_err(),
            "{text}"
        );
    }
    assert_eq!(
        super::super::literals::exact_number("0.5"),
        Ok(rational(1, 2))
    );
}
#[test]
fn macro_uses_see_definitions_added_after_an_earlier_preparation() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let parameter = vec![(Arc::from("a"), logic.numeric_sort())];
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("f"),
            parameter.clone(),
            logic.numeric_sort(),
            form("(+ a 1)"),
        );
        assert_eq!(first_operand_value(&env, "(* (f 1) x)"), Some(integer(2)));
        env.add_definition(
            Arc::from("g"),
            parameter,
            logic.numeric_sort(),
            form("(f (+ a 1))"),
        );
        assert_eq!(first_operand_value(&env, "(* (g 1) x)"), Some(integer(3)));
    }
}
#[test]
fn malformed_annotations_are_malformed_annotation_errors() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let env = environment(logic);
        for text in [
            "(! x)",
            "(! x (:named n))",
            "(! x 7)",
            "(! x :named 3)",
            "(! x :named)",
        ] {
            assert_eq!(
                super::super::file_driver::kind_name(&failure(&env, text)),
                "MalformedAnnotation",
                "{logic:?} {text}"
            );
        }
    }
}
