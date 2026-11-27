use super::*;
use crate::check_control::CheckControl;
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::reader::{measured_syntax_steps, NodeKind, ReadOutcome, SExpr, SExprReader, Syntax};
use std::sync::Arc;

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("term.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("{other:?}"),
    }
}
fn outcome(env: &RealSyntaxEnvironment, text: &str) -> RealSyntaxOutcome {
    let syntax = Syntax::from_tree(&form(text));
    prepare(
        syntax.root(),
        env,
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
}
fn graph(env: &RealSyntaxEnvironment, text: &str) -> PreparedRealSyntaxGraph {
    match outcome(env, text) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Error(e) => panic!("{text}: {e:?}"),
        RealSyntaxOutcome::Incomplete { bound } => panic!("incomplete {bound}"),
        RealSyntaxOutcome::Stopped(reason) => panic!("stopped {reason:?}"),
    }
}
fn failure(env: &RealSyntaxEnvironment, text: &str) -> RealSyntaxErrorKind {
    match outcome(env, text) {
        RealSyntaxOutcome::Error(e) => e.kind,
        _ => panic!("{text}: expected refusal"),
    }
}
fn environment(logic: RealSyntaxLogic) -> RealSyntaxEnvironment {
    let mut env = RealSyntaxEnvironment::new(logic);
    for name in ["x", "y"] {
        env.add_symbol(Arc::from(name), vec![], logic.numeric_sort());
    }
    env
}
fn integer(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}
fn real_logics() -> [RealSyntaxLogic; 3] {
    [
        RealSyntaxLogic::QfLra,
        RealSyntaxLogic::QfUflra,
        RealSyntaxLogic::QfRdl,
    ]
}

#[test]
fn unary_minus_constants_are_negative_in_real_and_integer_terms() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let env = environment(logic);
        for text in ["(- 3)", "(let ((k (- 3))) k)", "(let ((k (- 3))) (+ k 1))"] {
            let g = graph(&env, text);
            let value = if text.contains("+ k") { -2 } else { -3 };
            assert_eq!(g.nodes[g.root].constant(), Some(integer(value)), "{text}");
        }
    }
}
#[test]
fn negative_constant_in_a_macro_body_is_preserved_at_a_use() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("negative"),
            vec![],
            logic.numeric_sort(),
            form("(let ((k (- 3))) k)"),
        );
        let g = graph(&env, "(+ negative x)");
        assert_eq!(g.nodes[g.definitions[0].body].constant(), Some(integer(-3)));
    }
}
#[test]
fn boolean_singleton_lists_are_arity_errors_in_real_logics() {
    for logic in real_logics() {
        let env = environment(logic);
        for text in ["(true)", "(false)"] {
            assert_eq!(
                failure(&env, text),
                RealSyntaxErrorKind::Arity {
                    expected_min: 1,
                    expected_max: None,
                    actual: 0,
                }
            );
        }
    }
}
#[test]
fn constant_singleton_lists_are_arity_errors_in_real_logics() {
    for logic in real_logics() {
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("constant"),
            vec![],
            RealSyntaxSort::Real,
            form("1"),
        );
        for text in ["(x)", "(constant)"] {
            assert_eq!(
                failure(&env, text),
                RealSyntaxErrorKind::Arity {
                    expected_min: 1,
                    expected_max: None,
                    actual: 0,
                }
            );
        }
    }
}
#[test]
fn real_list_heads_are_non_symbol_head_errors() {
    for logic in real_logics() {
        let env = environment(logic);
        for text in [
            "((_ divisible 3) x)",
            "((as f Real) x)",
            "(() 1)",
            "((x) y)",
        ] {
            assert_eq!(
                failure(&env, text),
                RealSyntaxErrorKind::NonSymbolHead,
                "{text}"
            );
        }
    }
}
#[test]
fn real_macro_bodies_must_match_the_declared_result_sort() {
    let mut env = environment(RealSyntaxLogic::QfLra);
    env.add_definition(
        Arc::from("wrong"),
        vec![],
        RealSyntaxSort::Real,
        form("true"),
    );
    assert_eq!(
        failure(&env, "(+ wrong x)"),
        RealSyntaxErrorKind::SortMismatch {
            expected: RealSyntaxSort::Real,
            found: RealSyntaxSort::Boolean,
        }
    );
}
#[test]
fn real_macro_self_references_are_unknown_symbols() {
    for (params, body, text) in [
        (vec![], "self", "self"),
        (
            vec![(Arc::from("a"), RealSyntaxSort::Real)],
            "(self a)",
            "(self 1)",
        ),
    ] {
        let mut env = environment(RealSyntaxLogic::QfLra);
        env.add_definition(Arc::from("self"), params, RealSyntaxSort::Real, form(body));
        assert_eq!(failure(&env, text), RealSyntaxErrorKind::UnknownSymbol);
    }
}
#[test]
fn real_macro_forward_references_are_unknown_symbols() {
    for body in ["later", "(+ later 1)"] {
        let mut env = environment(RealSyntaxLogic::QfLra);
        env.add_definition(Arc::from("early"), vec![], RealSyntaxSort::Real, form(body));
        env.add_definition(Arc::from("later"), vec![], RealSyntaxSort::Real, form("1"));
        assert_eq!(failure(&env, "early"), RealSyntaxErrorKind::UnknownSymbol);
    }
}
#[test]
fn duplicate_macro_parameters_are_refused_in_both_numeric_dialects() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("dup"),
            vec![
                (Arc::from("a"), logic.numeric_sort()),
                (Arc::from("a"), logic.numeric_sort()),
            ],
            logic.numeric_sort(),
            form("a"),
        );
        assert_eq!(
            failure(&env, "(dup 1 2)"),
            RealSyntaxErrorKind::DuplicateBinder {
                name: Arc::from("a")
            }
        );
    }
}
#[test]
fn real_annotations_preserve_the_term_value_and_attributes() {
    for logic in real_logics() {
        let env = environment(logic);
        let g = graph(&env, "(! (- 3) :named negative :tag 7)");
        assert_eq!(g.nodes[g.root].constant(), Some(integer(-3)));
        let PreparedRealSyntaxNode::Annotated { attributes, .. } = &g.nodes[g.root] else {
            panic!("annotation")
        };
        assert_eq!(attributes.len(), 4);
    }
}
#[test]
fn real_division_chains_fold_left_to_right() {
    let env = environment(RealSyntaxLogic::QfLra);
    let g = graph(&env, "(/ 12 2 3)");
    assert_eq!(g.nodes[g.root].constant(), Some(integer(2)));
    let g = graph(&env, "(/ x 2 3)");
    assert_eq!(g.nodes[g.root].children().len(), 3);
    assert_eq!(
        failure(&env, "(/ x 2 y)"),
        RealSyntaxErrorKind::NotLinearDivisor
    );
    assert_eq!(failure(&env, "(/ x 2 0)"), RealSyntaxErrorKind::ZeroDivisor);
}
#[test]
fn real_operator_named_let_binders_shadow_builtins() {
    let env = environment(RealSyntaxLogic::QfLra);
    for name in ["not", "true", "false", "+"] {
        let g = graph(&env, &format!("(let (({name} 1)) {name})"));
        assert_eq!(g.nodes[g.root].constant(), Some(integer(1)));
    }
}
#[test]
fn real_non_uf_logics_refuse_function_signatures_without_uses() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfRdl] {
        let mut env = environment(logic);
        env.add_symbol(
            Arc::from("f"),
            vec![RealSyntaxSort::Real],
            RealSyntaxSort::Real,
        );
        assert!(matches!(
            failure(&env, "true"),
            RealSyntaxErrorKind::OutsideLogic { .. }
        ));
        let outcome =
            prepare_definitions_only(&env, &CheckControl::new(&CheckLimits::default()), 1000);
        assert!(matches!(
            outcome,
            RealSyntaxOutcome::Error(PreparedRealSyntaxError {
                kind: RealSyntaxErrorKind::OutsideLogic { .. },
                ..
            })
        ));
    }
}
#[test]
fn real_signatures_refuse_integer_sorts_without_uses() {
    for logic in real_logics() {
        let mut env = environment(logic);
        env.add_symbol(Arc::from("i"), vec![], RealSyntaxSort::Integer);
        assert_eq!(
            failure(&env, "true"),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("Int")
            }
        );
    }
}
#[test]
fn duplicate_real_declarations_are_refused_without_uses() {
    let mut env = environment(RealSyntaxLogic::QfLra);
    env.add_symbol(Arc::from("x"), vec![], RealSyntaxSort::Real);
    assert_eq!(
        failure(&env, "true"),
        RealSyntaxErrorKind::DuplicateDeclaration {
            namespace: "function",
            name: Arc::from("x")
        }
    );
}
const SIZE_FACTOR: usize = 4;
const LINEAR_GROWTH_LIMIT: usize = SIZE_FACTOR * 2;

fn linear_growth(small: usize, large: usize) -> bool {
    small > 0 && large < small * LINEAR_GROWTH_LIMIT
}
fn let_chain(bindings: usize) -> String {
    let mut text = String::from("(let (");
    for i in 0..bindings {
        text.push_str(&format!("(a{i} 0)"));
    }
    text.push_str(") a0)");
    text
}
fn annotation(attributes: usize) -> String {
    format!("(! 1 {})", ":tag 0 ".repeat(attributes))
}
fn assert_linear(build: fn(usize) -> String, small: usize) {
    let env = environment(RealSyntaxLogic::QfLra);
    let [small_text, large_text] = [small, small * SIZE_FACTOR].map(build);
    let [small_steps, large_steps] =
        [&small_text, &large_text].map(|text| measured_syntax_steps(|| drop(graph(&env, text))).1);
    assert!(
        linear_growth(small_steps, large_steps),
        "syntax traversal grew from {small_steps} to {large_steps} steps"
    );
}
#[test]
fn linear_work_guard_rejects_indexed_child_rescans() {
    let [small, large] = [16, 16 * SIZE_FACTOR].map(|size| {
        let syntax = Syntax::from_tree(&form(&format!("({})", "0 ".repeat(size))));
        let NodeKind::List(items) = syntax.root().kind() else {
            panic!("list")
        };
        measured_syntax_steps(|| {
            for index in 0..items.len() {
                std::hint::black_box(items.get(index));
            }
        })
        .1
    });
    assert_eq!([small, large], [16 * 15 / 2, 64 * 63 / 2]);
    assert!(!linear_growth(small, large));
}
#[test]
fn one_hundred_thousand_real_let_bindings_prepare_in_linear_time() {
    assert_linear(let_chain, 5_000);
    let env = environment(RealSyntaxLogic::QfLra);
    let g = graph(&env, &let_chain(100_000));
    assert_eq!(g.nodes[g.root].constant(), Some(integer(0)));
}
#[test]
fn one_hundred_thousand_annotation_attributes_prepare_in_linear_time() {
    assert_linear(annotation, 5_000);
    let env = environment(RealSyntaxLogic::QfLra);
    let g = graph(&env, &annotation(100_000));
    let PreparedRealSyntaxNode::Annotated { attributes, .. } = &g.nodes[g.root] else {
        panic!("annotation")
    };
    assert_eq!(attributes.len(), 200_000);
}
fn repeated_squares() -> String {
    let mut text = String::from("(let ((a0 9999999999)) ");
    for i in 1..=14 {
        text.push_str(&format!("(let ((a{i} (* a{} a{}))) ", i - 1, i - 1));
    }
    text.push_str("a14");
    text.push_str(&")".repeat(15));
    text
}
#[test]
fn repeated_constant_squaring_is_incomplete_in_both_numeric_dialects() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        assert!(matches!(
            outcome(&environment(logic), &repeated_squares()),
            RealSyntaxOutcome::Incomplete { .. }
        ));
    }
}
#[test]
fn macro_constant_squaring_is_incomplete_for_integer_uses() {
    let mut env = environment(RealSyntaxLogic::QfLia);
    env.add_definition(
        Arc::from("square"),
        vec![(Arc::from("a"), RealSyntaxSort::Integer)],
        RealSyntaxSort::Integer,
        form("(* a a)"),
    );
    let mut text = String::from("(let ((a0 9999999999)) ");
    for i in 1..=14 {
        text.push_str(&format!("(let ((a{i} (square a{}))) ", i - 1));
    }
    text.push_str("a14");
    text.push_str(&")".repeat(15));
    assert!(matches!(
        outcome(&env, &text),
        RealSyntaxOutcome::Incomplete { .. }
    ));
}
#[test]
fn real_function_arity_errors_report_declared_bounds() {
    let mut env = environment(RealSyntaxLogic::QfUflra);
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Real; 2],
        RealSyntaxSort::Real,
    );
    env.add_definition(
        Arc::from("macro"),
        vec![(Arc::from("a"), RealSyntaxSort::Real)],
        RealSyntaxSort::Real,
        form("a"),
    );
    for (text, arity, actual) in [("(f x)", 2, 1), ("(f x y 1)", 2, 3), ("(macro x y)", 1, 2)] {
        assert_eq!(
            failure(&env, text),
            RealSyntaxErrorKind::Arity {
                expected_min: arity,
                expected_max: Some(arity),
                actual
            }
        );
    }
}
#[test]
fn boolean_application_arity_errors_report_zero_bounds() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        assert_eq!(
            failure(&environment(logic), "(true 1)"),
            RealSyntaxErrorKind::Arity {
                expected_min: 0,
                expected_max: Some(0),
                actual: 1
            }
        );
    }
}
#[test]
fn borrowed_symbol_lookups_preserve_declaration_identity() {
    let env = environment(RealSyntaxLogic::QfLra);
    let g = graph(&env, "(let ((a x)) (+ a x))");
    assert_eq!(g.nodes[g.root].children().len(), 2);
    assert_eq!(g.nodes[g.root].sort(), RealSyntaxSort::Real);
}

#[test]
fn repeated_real_terms_do_not_rescan_unchanged_signatures() {
    let environments = [250, 250 * SIZE_FACTOR * SIZE_FACTOR].map(|symbols| {
        let mut env = environment(RealSyntaxLogic::QfLra);
        for i in 0..symbols {
            env.add_symbol(Arc::from(format!("s{i}")), vec![], RealSyntaxSort::Real);
        }
        env
    });
    let syntax = Syntax::from_tree(&form("true"));
    let control = CheckControl::new(&CheckLimits::default());
    for env in &environments {
        let prepare_one = || {
            assert!(matches!(
                prepare_term(syntax.root(), env, &control, 100),
                RealSyntaxOutcome::Prepared(_)
            ));
        };
        assert_eq!(measured_signature_checks(prepare_one).1, 1);
        let (_, checks) = measured_signature_checks(|| {
            for _ in 0..8_000 {
                prepare_one();
            }
        });
        assert_eq!(checks, 0, "unchanged signature was rescanned");
    }
}
#[test]
fn real_signature_checks_survive_declarations_clones_and_logic_changes() {
    let mut env = environment(RealSyntaxLogic::QfLra);
    graph(&env, "true");
    let mut clone = env.clone();
    clone.add_symbol(Arc::from("i"), vec![], RealSyntaxSort::Integer);
    assert_eq!(
        failure(&clone, "true"),
        RealSyntaxErrorKind::OutsideLogic {
            name: Arc::from("Int")
        }
    );
    graph(&env, "true");
    env.add_definition(
        Arc::from("dup"),
        vec![
            (Arc::from("a"), RealSyntaxSort::Real),
            (Arc::from("a"), RealSyntaxSort::Real),
        ],
        RealSyntaxSort::Real,
        form("a"),
    );
    assert!(matches!(
        failure(&env, "true"),
        RealSyntaxErrorKind::DuplicateBinder { .. }
    ));
    let mut env = environment(RealSyntaxLogic::QfUflra);
    graph(&env, "true");
    env.add_sort(Arc::from("S"));
    graph(&env, "true");
    env.add_sort(Arc::from("S"));
    assert!(matches!(
        failure(&env, "true"),
        RealSyntaxErrorKind::DuplicateDeclaration {
            namespace: "sort",
            ..
        }
    ));
    let mut env = environment(RealSyntaxLogic::QfLra);
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Real],
        RealSyntaxSort::Real,
    );
    assert!(matches!(
        failure(&env, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
    env.logic = RealSyntaxLogic::QfUflra;
    graph(&env, "true");
    env.logic = RealSyntaxLogic::QfLra;
    assert!(matches!(
        failure(&env, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
}

#[test]
fn boolean_definition_extensions_keep_signature_and_body_checks() {
    let mut env = environment(RealSyntaxLogic::QfUflra);
    graph(&env, "true");
    for index in 0..16 {
        let name = format!("flag{index}");
        env.add_definition(
            Arc::from(name.as_str()),
            vec![],
            RealSyntaxSort::Boolean,
            form("true"),
        );
        assert_eq!(
            graph(&env, &name).nodes.last().unwrap().sort(),
            RealSyntaxSort::Boolean
        );
    }
    let mut clone = env.clone();
    clone.discard_definition_bodies();
    assert!(clone.definitions.is_empty());
    graph(&clone, "(and flag0 flag15)");
    graph(&env, "flag15");
    for name in ["x", "flag0", "true"] {
        let mut invalid = env.clone();
        invalid.add_definition(
            Arc::from(name),
            vec![],
            RealSyntaxSort::Boolean,
            form("true"),
        );
        assert_eq!(
            failure(&invalid, "true"),
            RealSyntaxErrorKind::DuplicateDeclaration {
                namespace: "function",
                name: Arc::from(name),
            }
        );
    }
    let mut invalid = env.clone();
    invalid.add_definition(Arc::from("bad"), vec![], RealSyntaxSort::Boolean, form("x"));
    assert!(matches!(
        failure(&invalid, "true"),
        RealSyntaxErrorKind::SortMismatch {
            expected: RealSyntaxSort::Boolean,
            found: RealSyntaxSort::Real,
        }
    ));
    let mut invalid = env.clone();
    invalid.add_definition(Arc::from("bad"), vec![], RealSyntaxSort::Integer, form("0"));
    assert!(matches!(
        failure(&invalid, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
    let mut invalid = env.clone();
    invalid.add_definition(
        Arc::from("bad"),
        vec![
            (Arc::from("a"), RealSyntaxSort::Boolean),
            (Arc::from("a"), RealSyntaxSort::Boolean),
        ],
        RealSyntaxSort::Boolean,
        form("a"),
    );
    assert!(matches!(
        failure(&invalid, "true"),
        RealSyntaxErrorKind::DuplicateBinder { .. }
    ));
    let mut invalid = env.clone();
    invalid.add_symbol(Arc::from("i"), vec![], RealSyntaxSort::Integer);
    assert!(matches!(
        failure(&invalid, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
    invalid.add_definition(
        Arc::from("fresh"),
        vec![],
        RealSyntaxSort::Boolean,
        form("true"),
    );
    assert!(matches!(
        failure(&invalid, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Real],
        RealSyntaxSort::Real,
    );
    graph(&env, "true");
    env.logic = RealSyntaxLogic::QfLra;
    env.add_definition(
        Arc::from("fresh"),
        vec![],
        RealSyntaxSort::Boolean,
        form("true"),
    );
    assert!(matches!(
        failure(&env, "true"),
        RealSyntaxErrorKind::OutsideLogic { .. }
    ));
}

#[test]
fn discarded_parameterized_definitions_recheck_non_uf_signatures() {
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfUflra] {
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("identity"),
            vec![(Arc::from("a"), RealSyntaxSort::Real)],
            RealSyntaxSort::Real,
            form("a"),
        );
        graph(&env, "(identity x)");
        env.discard_definition_bodies();
        if logic.has_uf() {
            graph(&env, "(identity x)");
        } else {
            assert_eq!(
                failure(&env, "true"),
                RealSyntaxErrorKind::OutsideLogic {
                    name: Arc::from("identity")
                }
            );
        }
        let mut env = environment(logic);
        env.add_definition(
            Arc::from("flag"),
            vec![],
            RealSyntaxSort::Boolean,
            form("true"),
        );
        graph(&env, "flag");
        env.discard_definition_bodies();
        graph(&env, "flag");
    }
}

#[test]
fn named_arithmetic_commands_preserve_the_checked_unsat_answer() {
    let mut script = script::ArithmeticScript::new("QF_LRA").unwrap();
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    for text in [
        "(declare-const x Real)",
        "(declare-const b Bool)",
        "(assert (! (or (<= x 0) b) :named disjunction))",
        "(assert (! (>= x 2) :named bound))",
        "(assert (! (not b) :named forcing))",
    ] {
        let syntax = Syntax::from_tree(&form(text));
        script.validate_command(syntax.root(), &control).unwrap();
        script.command(syntax.root());
    }
    assert_eq!(
        script.check_for_core(control).answer,
        script::ScriptAnswer::Unsat
    );
}

#[test]
fn real_declarations_cannot_redeclare_core_functions_or_sorts() {
    for name in ["true", "not", "+"] {
        let mut env = environment(RealSyntaxLogic::QfLra);
        env.add_symbol(Arc::from(name), vec![], RealSyntaxSort::Real);
        assert_eq!(
            failure(&env, "true"),
            RealSyntaxErrorKind::DuplicateDeclaration {
                namespace: "function",
                name: Arc::from(name),
            }
        );
    }
    for name in ["Real", "Bool", "Int"] {
        let mut env = environment(RealSyntaxLogic::QfUflra);
        env.add_sort(Arc::from(name));
        assert_eq!(
            failure(&env, "true"),
            RealSyntaxErrorKind::DuplicateDeclaration {
                namespace: "sort",
                name: Arc::from(name),
            }
        );
    }
}

#[path = "tests_real_difference.rs"]
mod difference_logic;
#[path = "tests_real_macro_uses.rs"]
mod macro_uses;
#[path = "tests_outside_names.rs"]
mod outside_names;
fn nested_sums(depth: usize) -> String {
    format!("{}x{}", "(+ x ".repeat(depth), ")".repeat(depth))
}
fn preparation_allocations(env: &RealSyntaxEnvironment, text: &str) -> usize {
    let tree = form(text);
    let syntax = Syntax::from_tree(&tree);
    let control = CheckControl::new(&CheckLimits::default());
    crate::engine::sat::tests::measured_allocations(|| {
        drop(prepare(syntax.root(), env, &control, 1_000_000));
    })
}
#[test]
fn applications_allocate_a_fixed_number_of_times_each() {
    // The operand ids, the expected operand sorts and the operand constants: one vector each.
    const PER_APPLICATION: usize = 3;
    // Amortized growth of the walk's stacks and the node vector between the two sizes.
    const GROWTH: usize = 32;
    const DEPTH: usize = 2_000;
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfLia] {
        let env = environment(logic);
        let small = preparation_allocations(&env, &nested_sums(DEPTH));
        let large = preparation_allocations(&env, &nested_sums(2 * DEPTH));
        assert!(
            large - small <= PER_APPLICATION * DEPTH + GROWTH,
            "{logic:?}: {} allocations for {DEPTH} more applications",
            large - small
        );
    }
}
