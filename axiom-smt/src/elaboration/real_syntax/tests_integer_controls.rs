use super::model::*;
use super::prepare::prepare;
use super::tests_integer::{command_ok, command_refused, env, ok, prep, refused, source, value};
use crate::check_control::{CheckControl, StopReason};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use crate::reader::Syntax;
use std::sync::Arc;
use std::time::Duration;

#[test]
#[ignore = "corpus witness selected by environment"]
fn integer_deep_corpus_on_small_stack() {
    let path = std::env::var("ARITHMETIC_FILE").expect("ARITHMETIC_FILE");
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let stats = super::file_driver::read_file(
                &path,
                RealSyntaxLogic::QfLia,
                &CheckControl::new(&CheckLimits::default()),
                usize::MAX,
            );
            assert!(stats.result.is_ok(), "deep corpus file must read");
            assert!(stats.nodes > 526470);
            println!(
                "small_stack_bytes=262144 assertions={} nodes={}",
                stats.assertions, stats.nodes
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn integer_controls_during_definition_and_root_work() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    fn control() -> CheckControl {
        let ticks = AtomicUsize::new(0);
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || {
                if ticks.fetch_add(1, Ordering::Relaxed) > 2 {
                    Duration::from_secs(2)
                } else {
                    Duration::ZERO
                }
            },
        )
    }
    let text = format!("{}0{}", "(+ 1 ".repeat(1000), ")".repeat(1000));
    let form = source(&text);
    let syntax = Syntax::from_tree(&form);
    let e = env(RealSyntaxLogic::QfLia);
    assert!(matches!(
        prepare(syntax.root(), &e, &control(), 10000),
        RealSyntaxOutcome::Stopped(StopReason::TimedOut)
    ));
    let mut e = env(RealSyntaxLogic::QfLia);
    e.add_definition(Arc::from("long"), vec![], RealSyntaxSort::Integer, form);
    let root = source("long");
    let syntax = Syntax::from_tree(&root);
    assert!(matches!(
        prepare(syntax.root(), &e, &control(), 10000),
        RealSyntaxOutcome::Stopped(StopReason::TimedOut)
    ));
}

#[test]
fn integer_definition_summaries_keep_fanned_calls_shared() {
    let mut e = env(RealSyntaxLogic::QfLia);
    e.add_definition(
        Arc::from("f0"),
        vec![(Arc::from("p"), RealSyntaxSort::Integer)],
        RealSyntaxSort::Integer,
        source("p"),
    );
    for id in 1..200 {
        e.add_definition(
            Arc::from(format!("f{id}")),
            vec![(Arc::from("p"), RealSyntaxSort::Integer)],
            RealSyntaxSort::Integer,
            source(&format!("(f{} (f{} p))", id - 1, id - 1)),
        );
    }
    value(&e, "(f199 7)", "7");
    let graph = ok(&e, "(f199 x)");
    assert_eq!(graph.definitions.len(), 200);
}

#[test]
fn integer_lexical_failures_are_separate_from_preparation() {
    let stats = super::file_driver::read_commands(
        "(assert 01)",
        RealSyntaxLogic::QfLia,
        &CheckControl::new(&CheckLimits::default()),
        100,
    );
    assert!(matches!(
        stats.result,
        Err(super::file_driver::FileFailure::Reader(_))
    ));
}

#[test]
fn integer_difference_refusal_locates_the_atom() {
    let e = env(RealSyntaxLogic::QfIdl);
    let text = "(and (= x 0) (<= (+ x y) 3))";
    let RealSyntaxOutcome::Error(error) = prep(&e, text) else {
        panic!("IDL refusal")
    };
    assert_eq!(&text[error.span.start..error.span.end], "(<= (+ x y) 3)");
}

#[test]
fn integer_named_terms_cannot_capture_shadowed_globals() {
    command_ok(
        RealSyntaxLogic::QfLia,
        "(define-fun f ((p Int)) Int (! 7 :named N)) (assert (= N (f 3)))",
    );
    command_refused(
        RealSyntaxLogic::QfLia,
        "(declare-const p Int) (assert (let ((p 1)) (! (= p 1) :named N)))",
        "MalformedDefinition",
    );
    command_ok(RealSyntaxLogic::QfLia,"(declare-const p Int) (assert (let ((p 2)) (! (let ((p 1)) (= p 1)) :named N))) (assert N)");
}
#[test]
fn integer_reachable_deep_graph_print_clone_and_drop() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let depth = 200000;
            let text = format!("{}0{}", "(+ 1 ".repeat(depth), ")".repeat(depth));
            let e = env(RealSyntaxLogic::QfLia);
            let g = ok(&e, &text);
            assert_eq!(g.nodes.len(), depth * 2 + 1);
            assert_eq!(
                g.nodes[g.root].constant(),
                Some(ExactRational::from_integer(ExactInteger::from(
                    depth as i64
                )))
            );
            let cloned = g.clone();
            drop(g);
            let printed = super::printing::term(&cloned, cloned.root, &e, &[], &[], false);
            assert!(printed.len() > depth * 20);
            drop(cloned);
            drop(printed);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn integer_library_counts_match_archive_manifests() {
    let counts = include_str!("../../../tests/fixtures/int-text/library-counts.tsv");
    let expected = [
        ("QF_LIA", 13306),
        ("QF_IDL", 2528),
        ("QF_UFLIA", 659),
        ("QF_UFIDL", 628),
    ];
    for (line, (logic, total)) in counts.lines().zip(expected) {
        let row: Vec<_> = line.split('\t').collect();
        assert_eq!(
            row,
            [logic, &total.to_string(), &total.to_string(), "0", "0"]
        );
    }
    assert_eq!(counts.lines().count(), 4);
}

#[test]
fn integer_uf_signature_matrix_and_sort_conditionals() {
    let mut e = env(RealSyntaxLogic::QfUflia);
    let s = e.add_sort(Arc::from("S"));
    for n in ["p", "q"] {
        e.add_symbol(Arc::from(n), vec![], RealSyntaxSort::Uninterpreted(s));
    }
    e.add_symbol(
        Arc::from("two"),
        vec![RealSyntaxSort::Integer, RealSyntaxSort::Boolean],
        RealSyntaxSort::Integer,
    );
    e.add_symbol(
        Arc::from("toS"),
        vec![RealSyntaxSort::Integer],
        RealSyntaxSort::Uninterpreted(s),
    );
    ok(&e, "(two x b)");
    refused(&e, "(two b x)", "SortMismatch");
    ok(&e, "(ite b p q)");
    ok(&e, "((as toS S) x)");
    ok(&e, "(distinct p q)");
    refused(&e, "(ite b p x)", "SortMismatch");
    e.add_symbol(Arc::from("1"), vec![], RealSyntaxSort::Integer);
    let g = ok(&e, "|1|");
    assert!(g.nodes[g.root].constant().is_none());
    value(&e, "1", "1");
}

/// Every line of `text` that names the reader names the arithmetic script driver.
fn names_only_the_script_driver(text: &str) -> Result<(), String> {
    match text.lines().find(|line| {
        line.contains("real_syntax")
            && !line.contains("real_syntax::script::")
            && !line.trim_end().ends_with("real_syntax::script;")
    }) {
        Some(line) => Err(format!("names more than the script driver: {line}")),
        None => Ok(()),
    }
}

#[test]
fn the_family_check_admits_the_script_driver_only() {
    assert!(names_only_the_script_driver(
        "use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer};\n\
         use crate::elaboration::real_syntax::script;\n"
    )
    .is_ok());
    for line in [
        "use crate::elaboration::real_syntax::lowering::decide;",
        "use crate::elaboration::real_syntax::{script, RealSyntaxLogic};",
        "use crate::elaboration::real_syntax;",
    ] {
        assert!(names_only_the_script_driver(line).is_err(), "{line}");
    }
}

/// Outside its module the reader is reached only through the arithmetic script driver, by the
/// script route's arithmetic family and its test-only replay checks.
#[test]
fn integer_reader_stays_unreachable_from_binary() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let replay_tests = root.join("script_route/named_core_tests.rs");
    assert!(
        std::fs::read_to_string(root.join("script_route/named_core.rs"))
            .unwrap()
            .contains("\n#[cfg(test)]\n#[path = \"named_core_tests.rs\"]\nmod tests;\n"),
        "named-core replay tests are not gated by cfg(test)"
    );
    let mut directories = vec![root.clone()];
    let owned = root.join("elaboration/real_syntax");
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path == owned {
                continue;
            }
            if path.is_dir() {
                directories.push(path);
                continue;
            }
            if path.extension().is_some_and(|extension| extension == "rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                if path == root.join("elaboration.rs") {
                    assert_eq!(
                        text.lines()
                            .filter(|line| line.contains("real_syntax"))
                            .collect::<Vec<_>>(),
                        ["pub(crate) mod real_syntax;"]
                    );
                } else if path == root.join("script_route/arithmetic.rs") || path == replay_tests {
                    names_only_the_script_driver(&text).unwrap();
                } else if path != root.join("elaboration/real_syntax.rs") {
                    assert!(
                        !text.contains("real_syntax"),
                        "reader reference outside its module: {}",
                        path.display()
                    );
                }
            }
        }
    }
}

#[test]
fn integer_named_numerals_do_not_capture_quoted_digit_binders() {
    command_ok(
        RealSyntaxLogic::QfLia,
        "(assert (let ((|1| 2)) (! (= 1 1) :named N))) (assert N)",
    );
}

#[path = "tests_integer_difference.rs"]
mod difference_tests;
