use super::model::*;
use super::prepare::prepare;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome, SExpr, SExprReader, Syntax};
use std::sync::Arc;
use std::time::Duration;

pub(super) fn source(text: &str) -> SExpr {
    let mut reader = SExprReader::new("integer.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        _ => panic!("form"),
    }
}
pub(super) fn env(logic: RealSyntaxLogic) -> RealSyntaxEnvironment {
    let mut env = RealSyntaxEnvironment::new(logic);
    for name in ["x", "y", "z", "a"] {
        env.add_symbol(Arc::from(name), vec![], logic.numeric_sort());
    }
    for name in ["b", "c", "d"] {
        env.add_symbol(Arc::from(name), vec![], RealSyntaxSort::Boolean);
    }
    env
}
pub(super) fn prep(env: &RealSyntaxEnvironment, text: &str) -> RealSyntaxOutcome {
    let form = source(text);
    let syntax = Syntax::from_tree(&form);
    prepare(
        syntax.root(),
        env,
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
}
pub(super) fn ok(env: &RealSyntaxEnvironment, text: &str) -> PreparedRealSyntaxGraph {
    match prep(env, text) {
        RealSyntaxOutcome::Prepared(g) => g,
        RealSyntaxOutcome::Error(e) => panic!("{text}: {e:?}"),
        _ => panic!("{text}: stopped"),
    }
}
pub(super) fn refused(env: &RealSyntaxEnvironment, text: &str, kind: &str) {
    match prep(env, text) {
        RealSyntaxOutcome::Error(e) => assert_eq!(
            super::file_driver::kind_name(&e.kind),
            kind,
            "{text}: {e:?}"
        ),
        _ => panic!("{text}: expected {kind}"),
    }
}
pub(super) fn value(env: &RealSyntaxEnvironment, text: &str, expected: &str) {
    let graph = ok(env, text);
    assert_eq!(
        graph.nodes[graph.root].constant(),
        Some(ExactRational::from_integer(
            ExactInteger::parse(expected).unwrap()
        )),
        "{text}"
    );
}
pub(super) fn retained(
    env: &RealSyntaxEnvironment,
    text: &str,
    op: RealSyntaxOperator,
    arity: usize,
) {
    let g = ok(env, text);
    let PreparedRealSyntaxNode::Application {
        operator, children, ..
    } = &g.nodes[g.root]
    else {
        panic!("application")
    };
    assert_eq!(*operator, op);
    assert_eq!(children.len(), arity);
}
#[test]
fn integer_conditional_sorts() {
    let e = env(RealSyntaxLogic::QfLia);
    retained(&e, "(ite b x y)", RealSyntaxOperator::Ite, 3);
    ok(&e, "(ite b c d)");
    refused(&e, "(ite x x y)", "SortMismatch");
    refused(&e, "(ite b x c)", "SortMismatch");
}
#[test]
fn integer_parallel_let_shadowing_sharing() {
    let e = env(RealSyntaxLogic::QfLia);
    value(&e, "(let ((a 7)) (let ((a 1) (q a)) (+ a q)))", "8");
    value(&e, "(let ((true 4)) (+ true 1))", "5");
    let g = ok(&e, "(let ((p (+ x 1))) (+ p p))");
    assert_eq!(g.nodes[g.root].children()[0], g.nodes[g.root].children()[1]);
    refused(&e, "(let ((p 1) (p 2)) p)", "DuplicateBinder");
}
#[test]
fn integer_uf_signatures_namespaces() {
    let mut e = env(RealSyntaxLogic::QfUflia);
    e.add_symbol(
        Arc::from("1"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    ok(&e, "(|1| x)");
    refused(&e, "(1 x)", "NonSymbolHead");
    refused(&e, "(let ((|1| 7)) (as 1 Int))", "NonSymbolHead");
    let sort = e.add_sort(Arc::from("f"));
    e.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer; 13],
        RealSyntaxSort::Integer,
    );
    e.add_symbol(
        Arc::from("quoted name"),
        vec![],
        RealSyntaxSort::Uninterpreted(sort),
    );
    assert_eq!(e.sort_by_name.get("f"), Some(&sort));
    assert!(e.symbol_by_name.contains_key("f"));
    ok(&e, "|quoted name|");
    ok(&e, &format!("(f {})", vec!["x"; 13].join(" ")));
    refused(&e, "(f x)", "Arity");
    refused(
        &e,
        &format!("(f b {})", ["x"; 12].join(" ")),
        "SortMismatch",
    );
}
#[test]
fn integer_profile_declarations() {
    for logic in [RealSyntaxLogic::QfLia, RealSyntaxLogic::QfIdl] {
        command_refused(logic, "(declare-fun f (Int) Int)", "OutsideLogic");
        command_refused(logic, "(declare-sort S 0)", "OutsideLogic");
        command_ok(logic, "(declare-const k Int) (assert (= k 0))");
    }
    for logic in [RealSyntaxLogic::QfUflia, RealSyntaxLogic::QfUfidl] {
        command_ok(
            logic,
            "(declare-sort S 0) (declare-fun f (Int) Int) (declare-const p S) (assert (= (f 1) 2))",
        );
    }
    let mut pure = env(RealSyntaxLogic::QfLia);
    pure.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    refused(&pure, "(f x)", "OutsideLogic");
    assert!(!RealSyntaxLogic::QfLia.has_uf());
    assert!(!RealSyntaxLogic::QfIdl.has_uf());
    assert!(RealSyntaxLogic::QfUflia.has_uf());
    assert!(RealSyntaxLogic::QfUfidl.has_uf());
}
#[test]
fn integer_shared_macro_specialization() {
    let mut e = env(RealSyntaxLogic::QfLia);
    e.add_definition(
        Arc::from("k"),
        vec![],
        RealSyntaxSort::Integer,
        source("(+ 1 2)"),
    );
    e.add_definition(
        Arc::from("f"),
        vec![
            (Arc::from("p"), RealSyntaxSort::Integer),
            (Arc::from("q"), RealSyntaxSort::Integer),
        ],
        RealSyntaxSort::Integer,
        source("(* p q)"),
    );
    value(&e, "k", "3");
    ok(&e, "(+ (f 3 x) (f 2 y))");
    refused(&e, "(f x y)", "NotLinearProduct");
    e.add_definition(
        Arc::from("ddiv"),
        vec![
            (Arc::from("p"), RealSyntaxSort::Integer),
            (Arc::from("q"), RealSyntaxSort::Integer),
        ],
        RealSyntaxSort::Integer,
        source("(div p q)"),
    );
    ok(&e, "(ddiv x k)");
    refused(&e, "(ddiv x y)", "NotLinearDivisor");
    e.add_definition(
        Arc::from("zero"),
        vec![],
        RealSyntaxSort::Integer,
        source("(- 2 2)"),
    );
    refused(&e, "(div x zero)", "ZeroDivisor");
    let g = ok(&e, "(+ (f 3 x) (f 2 y))");
    assert_eq!(g.definitions.len(), 4);
}
#[test]
fn integer_definition_scope_and_result() {
    for text in [
        "(declare-const x Int) (declare-const x Int)",
        "(define-fun x () Int 1) (declare-const x Int)",
        "(declare-const x Int) (define-fun x () Int 1)",
        "(declare-sort S 0) (declare-sort S 0)",
    ] {
        command_refused(RealSyntaxLogic::QfUflia, text, "DuplicateDeclaration");
    }
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun f () Int x) (declare-const x Int)",
        "UnknownSymbol",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun f () Int g) (define-fun g () Int 1)",
        "UnknownSymbol",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun-rec f ((p Int)) Int (f p))",
        "UnsupportedCommand",
    );
    // Repeated formal names remain an open reference case, matching the accepted design.
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun f ((p Int) (p Int)) Int p) (assert (= (f 1 2) 2))",
        "DuplicateBinder",
    );
    let mut e = env(RealSyntaxLogic::QfLia);
    e.add_definition(
        Arc::from("self"),
        vec![],
        RealSyntaxSort::Integer,
        source("self"),
    );
    refused(&e, "self", "UnknownSymbol");
    let mut e = env(RealSyntaxLogic::QfLia);
    e.add_definition(
        Arc::from("wrong"),
        vec![],
        RealSyntaxSort::Integer,
        source("true"),
    );
    refused(&e, "wrong", "SortMismatch");
}
#[test]
fn integer_qualified_and_annotated_terms() {
    let mut e = env(RealSyntaxLogic::QfUflia);
    e.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    ok(&e, "(as x Int)");
    value(&e, "(let ((x 7)) (as x Int))", "7");
    ok(&e, "((as f Int) x)");
    refused(&e, "(as x Bool)", "SortMismatch");
    let g = ok(&e, "(! (+ x 1) :named n :weight 3)");
    assert!(
        matches!(&g.nodes[g.root],PreparedRealSyntaxNode::Annotated { attributes, .. } if attributes.len()==4)
    );
    refused(&e, "(! x :named)", "MalformedAnnotation");
    command_ok(
        RealSyntaxLogic::QfLia,
        "(declare-const x Int) (assert (! (= x 1) :named N)) (assert N)",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(assert (let ((p 1)) (! (= p 1) :named N)))",
        "MalformedDefinition",
    );
}
#[test]
fn integer_exclusions_are_typed() {
    command_refused(
        RealSyntaxLogic::QfUflia,
        "(declare-fun f (Int))",
        "MalformedDeclaration",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun f () Int)",
        "MalformedDefinition",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(define-fun f bad Int 3)",
        "MalformedDefinition",
    );
    let e = env(RealSyntaxLogic::QfLia);
    for s in [
        "(to_real x)",
        "(to_int x)",
        "(is_int x)",
        "(/ x 2)",
        "(forall ((p Int)) (= p x))",
        "(exists ((p Int)) true)",
        "(select x y)",
        "(store x y z)",
        "(bvadd x y)",
        "(str.len x)",
        "(fp.add x y)",
        "(^ x 2)",
    ] {
        refused(&e, s, "OutsideLogic");
    }
    refused(&e, "(missing x)", "UnknownSymbol");
    for text in [
        "(push 1)",
        "(pop 1)",
        "(declare-datatypes () ())",
        "(define-sort S () Int)",
        "(reset)",
        "(check-sat-assuming ())",
        "(check-sat)(check-sat)",
        "(set-option :incremental true)",
    ] {
        command_refused(RealSyntaxLogic::QfLia, text, "UnsupportedCommand");
    }
    assert!(super::file_driver::read_commands(
        "(set-option :incremental false)(assert true)(check-sat)",
        RealSyntaxLogic::QfLia,
        &CheckControl::new(&CheckLimits::default()),
        100,
    )
    .result
    .is_ok());
    command_refused(
        RealSyntaxLogic::QfLia,
        "(declare-const x Real)",
        "OutsideLogic",
    );
    let stats = super::file_driver::read_commands(
        "(declare-const a (Array Int Int))",
        RealSyntaxLogic::QfLia,
        &CheckControl::new(&CheckLimits::default()),
        100,
    );
    assert!(
        matches!(stats.result,Err(super::file_driver::FileFailure::Preparation(RealSyntaxOutcome::Error(PreparedRealSyntaxError {kind:RealSyntaxErrorKind::OutsideLogic {name},..}))) if name.as_ref()=="Array")
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(declare-const x Missing)",
        "UnknownSort",
    );
}
#[test]
fn arithmetic_reader_ignores_unused_metadata_attributes() {
    for logic in [
        RealSyntaxLogic::QfNra,
        RealSyntaxLogic::QfNia,
        RealSyntaxLogic::QfLra,
        RealSyntaxLogic::QfRdl,
        RealSyntaxLogic::QfUflra,
        RealSyntaxLogic::QfLia,
        RealSyntaxLogic::QfIdl,
        RealSyntaxLogic::QfUflia,
        RealSyntaxLogic::QfUfidl,
    ] {
        let stats = super::file_driver::read_commands(
            "(set-info :author \"author\")(set-info :custom)\
             (set-info :custom-value (nested value))(set-info :status unsat)\
             (assert true)(check-sat)",
            logic,
            &CheckControl::new(&CheckLimits::default()),
            100,
        );
        assert!(stats.result.is_ok(), "{logic:?}");
        assert_eq!(stats.status.as_deref(), Some("unsat"));
        assert_eq!(stats.assertions, 1);
        for text in ["(set-info :status)", "(set-option :incremental)"] {
            command_refused(logic, text, "UnsupportedCommand");
        }
    }
}

#[test]
fn integer_difference_profile() {
    let mut e = env(RealSyntaxLogic::QfUfidl);
    e.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Integer,
    );
    for s in [
        "(<= (- x y) 3)",
        "(>= 3 (- x y))",
        "(<= x (+ y 3))",
        "(<= x 3)",
        "(<= (- (f x) (ite b y z)) 3)",
        "(<= (- (f x) (f x)) 0)",
    ] {
        ok(&e, s);
    }
    for s in ["(<= (+ x y) 3)", "(<= (* 2 x) y)"] {
        refused(&e, s, "NotDifferenceLogic");
    }
}
#[test]
fn integer_deep_and_wide_stacks() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let depth = 200000;
            let text = format!("{}0{}", "(let ((p 0)) ".repeat(depth), ")".repeat(depth));
            let e = env(RealSyntaxLogic::QfLia);
            let g = ok(&e, &text);
            assert_eq!(g.nodes.len(), depth + 1);
            let printed = super::printing::term(&g, g.root, &e, &[], &[], false);
            assert!(printed.contains("0"));
            drop(g);
            let wide = format!("(+ {})", vec!["1"; 200000].join(" "));
            value(&e, &wide, "200000");
        })
        .unwrap()
        .join()
        .unwrap();
}
#[test]
fn integer_stop_and_exact_budget() {
    let mut defined = env(RealSyntaxLogic::QfLia);
    defined.add_definition(
        Arc::from("id"),
        vec![(Arc::from("p"), RealSyntaxSort::Integer)],
        RealSyntaxSort::Integer,
        source("p"),
    );
    let term = source("(id 7)");
    let term = Syntax::from_tree(&term);
    assert!(matches!(
        prepare(
            term.root(),
            &defined,
            &CheckControl::new(&CheckLimits::default()),
            2
        ),
        RealSyntaxOutcome::Incomplete { bound: 2 }
    ));
    assert!(matches!(
        prepare(
            term.root(),
            &defined,
            &CheckControl::new(&CheckLimits::default()),
            3
        ),
        RealSyntaxOutcome::Prepared(_)
    ));
    let e = env(RealSyntaxLogic::QfLia);
    let form = source("(+ 1 2)");
    let syntax = Syntax::from_tree(&form);
    for budget in [0, 1, 2] {
        assert!(matches!(
            prepare(
                syntax.root(),
                &e,
                &CheckControl::new(&CheckLimits::default()),
                budget
            ),
            RealSyntaxOutcome::Incomplete { .. }
        ));
    }
    assert!(matches!(
        prepare(
            syntax.root(),
            &e,
            &CheckControl::new(&CheckLimits::default()),
            3
        ),
        RealSyntaxOutcome::Prepared(_)
    ));
    let stopped = super::file_driver::read_commands(
        "(assert true)",
        RealSyntaxLogic::QfLia,
        &CheckControl::new(&CheckLimits::default()),
        0,
    );
    assert!(matches!(
        stopped.result,
        Err(super::file_driver::FileFailure::Preparation(
            RealSyntaxOutcome::Incomplete { bound: 0 }
        ))
    ));
    let limits = CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    };
    assert!(matches!(
        prepare(syntax.root(), &e, &CheckControl::new(&limits), 100),
        RealSyntaxOutcome::Stopped(StopReason::TimedOut)
    ));
}

pub(super) fn command_ok(logic: RealSyntaxLogic, text: &str) {
    let stats = super::file_driver::read_commands(
        text,
        logic,
        &CheckControl::new(&CheckLimits::default()),
        1000000,
    );
    if let Err(super::file_driver::FileFailure::Preparation(outcome)) = stats.result {
        match outcome {
            RealSyntaxOutcome::Error(e) => panic!("{text}: {e:?}"),
            _ => panic!("stopped"),
        }
    }
}
pub(super) fn command_refused(logic: RealSyntaxLogic, text: &str, kind: &str) {
    let stats = super::file_driver::read_commands(
        text,
        logic,
        &CheckControl::new(&CheckLimits::default()),
        1000000,
    );
    match stats.result {
        Err(super::file_driver::FileFailure::Preparation(RealSyntaxOutcome::Error(e))) => {
            assert_eq!(
                super::file_driver::kind_name(&e.kind),
                kind,
                "{text}: {e:?}"
            )
        }
        _ => panic!("{text}: expected {kind}"),
    }
}

#[path = "tests_integer_forms.rs"]
mod forms;
