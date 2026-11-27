use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

fn read(text: &str) -> Result<Prepared, Failure> {
    let mut reader = FormReader::new("test.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("form");
    };
    prepare(
        form,
        &Environment::default(),
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
}

#[test]
fn literal_exactness_and_fit() {
    let graph = read("(_ bv18446744073709551616 65)").unwrap();
    assert_eq!(graph.nodes[graph.root].sort, Sort::bits(65).unwrap());
    assert!(
        matches!(&graph.nodes[graph.root].kind, Kind::Literal(value) if value.to_string() == "18446744073709551616")
    );
    assert!(matches!(
        read("(_ bv2 1)"),
        Err(Failure::Invalid(Error {
            kind: ErrorKind::LiteralDoesNotFit { width: 1, bits: 2 },
            ..
        }))
    ));
}

#[test]
fn local_boolean_spellings_resolve_to_their_bindings() {
    for name in ["true", "false", "and", "0", "#x00", ":named", "let"] {
        let graph = read(&format!("(let ((|{name}| #x01)) |{name}|)")).unwrap();
        assert!(
            matches!(&graph.nodes[graph.root].kind, Kind::Literal(value) if value.to_string() == "1")
        );
    }
}

fn environment(prefix: &str) -> Environment {
    let mut env = Environment::default();
    let mut reader = FormReader::new("test.smt2");
    reader.feed(prefix.as_bytes()).unwrap();
    reader.finish();
    let control = CheckControl::new(&CheckLimits::default());
    let mut census = super::driver::Census::default();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        super::driver::command(form, &mut env, &mut census, &control, usize::MAX).unwrap();
    }
    env
}

fn term(text: &str, env: &Environment) -> Prepared {
    let mut reader = FormReader::new("test.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term");
    };
    prepare(
        form,
        env,
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
    .unwrap()
}

#[test]
fn hand_vocabulary_sort_width_and_identity() {
    for (row, line) in include_str!("../../../tests/fixtures/bv-text/hand.tsv")
        .lines()
        .enumerate()
    {
        let f: Vec<_> = line.split('\t').collect();
        let env = environment(f[0]);
        let graph = term(f[1], &env);
        let expected = if f[2] == "Bool" {
            Sort::Bool
        } else {
            Sort::bits(f[3].parse().unwrap()).unwrap()
        };
        assert_eq!(graph.nodes[graph.root].sort, expected, "row {row}");
        if f[4] != "literal" {
            assert!(
                matches!(graph.nodes[graph.root].kind, Kind::Apply { operator, .. } if operator.name() == f[4]),
                "row {row}"
            );
        }
        let printed = super::printer::print(
            &graph,
            &env,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX,
        )
        .unwrap();
        let again = term(&printed, &Environment::default());
        assert_eq!(again.nodes[again.root].sort, expected);
    }
}

#[test]
fn malformed_typed_errors_and_spans() {
    for (row, line) in include_str!("../../../tests/fixtures/bv-text/malformed.tsv")
        .lines()
        .enumerate()
    {
        let f: Vec<_> = line.split('\t').collect();
        let mut reader = FormReader::new("test.smt2");
        reader.feed(f[0].as_bytes()).unwrap();
        reader.finish();
        let mut env = Environment::default();
        let mut census = super::driver::Census::default();
        let control = CheckControl::new(&CheckLimits::default());
        let mut found = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            if let Err(e) =
                super::driver::command(form, &mut env, &mut census, &control, usize::MAX)
            {
                found = Some(e);
                break;
            }
        }
        let Some(Failure::Invalid(error)) = found else {
            panic!("row {row} accepted");
        };
        let name = match &error.kind {
            ErrorKind::UnknownSymbol(_) => "UnknownSymbol",
            ErrorKind::Arity { .. } => "Arity",
            ErrorKind::SortMismatch { .. } => "SortMismatch",
            ErrorKind::WidthMismatch { .. } => "WidthMismatch",
            ErrorKind::IndexOutOfRange { .. } => "IndexOutOfRange",
            ErrorKind::LiteralDoesNotFit { .. } => "LiteralDoesNotFit",
            ErrorKind::WidthOrCountDoesNotFit { .. } => "WidthOrCountDoesNotFit",
            ErrorKind::WidthOverflow { .. } => "WidthOverflow",
            ErrorKind::InvalidCount { .. } => "InvalidCount",
            ErrorKind::OutsideLogic { .. } => "OutsideLogic",
            ErrorKind::DuplicateBinding(_) => "DuplicateBinding",
        };
        assert_eq!(name, f[1], "row {row}: {error:?}");
        assert_eq!(
            (error.span.start, error.span.end),
            (f[2].parse().unwrap(), f[3].parse().unwrap()),
            "row {row}: {error:?}"
        );
    }
}

#[test]
fn let_parallel_shadowing_and_dag_sharing() {
    let graph = read("(let ((x #b0) (y #b1)) (let ((x y) (y x)) (concat x y)))").unwrap();
    assert_eq!(graph.binding_forms, 2);
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("concat");
    };
    assert!(matches!(&graph.nodes[arguments[0]].kind, Kind::Literal(v) if v.to_string() == "1"));
    assert!(matches!(&graph.nodes[arguments[1]].kind, Kind::Literal(v) if v.to_string() == "0"));
    let graph = read("(let ((x #b0)) (let ((x #b1)) (concat x x)))").unwrap();
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("concat");
    };
    assert_eq!(arguments[0], arguments[1]);
    assert!(matches!(&graph.nodes[arguments[0]].kind, Kind::Literal(v) if v.to_string() == "1"));
    assert_eq!(graph.nodes.len(), 3);
}

#[test]
fn definitions_keep_parameters_and_calls_shared() {
    let env = environment("(define-fun f ((p (_ BitVec 100))) (_ BitVec 100) (bvsub p p))");
    let body = &env.definitions[0].body;
    let Kind::Apply { arguments, .. } = &body.nodes[body.root].kind else {
        panic!("sub");
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(body.nodes.len(), 2);
    let graph = term("(let ((x (f (_ bv1 100)))) (bvadd x x))", &env);
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("add");
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(graph.nodes.len(), 3);
    assert!(matches!(
        graph.nodes[arguments[0]].kind,
        Kind::Call { definition: 0, .. }
    ));
}

#[test]
fn associative_forms_nest_left_without_operator_rewrite() {
    for op in ["concat", "bvand", "bvor", "bvxor", "bvadd", "bvmul"] {
        let graph = read(&format!("({op} #b0 #b1 #b0)")).unwrap();
        let Kind::Apply {
            operator,
            arguments,
        } = &graph.nodes[graph.root].kind
        else {
            panic!("operator");
        };
        assert_eq!(operator.name(), op);
        assert!(
            matches!(graph.nodes[arguments[0]].kind, Kind::Apply { operator: inner, .. } if inner == *operator)
        );
        assert!(matches!(graph.nodes[arguments[1]].kind, Kind::Literal(_)));
    }
    let graph = read("(bvsub (bvsub #b1 #b0) #b1)").unwrap();
    let Kind::Apply {
        operator,
        arguments,
    } = &graph.nodes[graph.root].kind
    else {
        panic!("operator");
    };
    assert_eq!(*operator, Operator::Subtract);
    assert!(matches!(
        graph.nodes[arguments[0]].kind,
        Kind::Apply {
            operator: Operator::Subtract,
            ..
        }
    ));
}

#[test]
fn width_count_index_and_literal_boundaries() {
    for n in [
        2_147_483_647u64,
        2_147_483_648,
        4_294_967_295,
        4_294_967_296,
    ] {
        let mut reader = FormReader::new("test.smt2");
        reader.feed(format!("(_ BitVec {n})").as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("sort");
        };
        if let Ok(w) = u32::try_from(n) {
            assert_eq!(sort(form).unwrap(), Sort::bits(w).unwrap());
            for text in [format!("(_ bv1 {n})"), format!("((_ repeat {n}) #b1)")] {
                let graph = read(&text).unwrap();
                assert_eq!(graph.nodes[graph.root].sort, Sort::bits(w).unwrap());
            }
            let result = read(&format!("((_ extract {n} 0) (_ bv0 4294967295))"));
            if w < u32::MAX {
                let graph = result.unwrap();
                assert_eq!(graph.nodes[graph.root].sort, Sort::bits(w + 1).unwrap());
            } else {
                assert!(matches!(
                    result,
                    Err(Failure::Invalid(Error {
                        kind: ErrorKind::IndexOutOfRange { .. },
                        ..
                    }))
                ));
            }
        } else {
            assert!(matches!(
                sort(form),
                Err(Error {
                    kind: ErrorKind::WidthOrCountDoesNotFit { .. },
                    ..
                })
            ));
            for text in [
                format!("(_ bv1 {n})"),
                format!("((_ repeat {n}) #b1)"),
                format!("((_ extract {n} 0) #b1)"),
            ] {
                assert!(matches!(
                    read(&text),
                    Err(Failure::Invalid(Error {
                        kind: ErrorKind::WidthOrCountDoesNotFit { .. },
                        ..
                    }))
                ));
            }
        }
        let graph = read(&format!("(_ bv{n} 33)")).unwrap();
        assert!(
            matches!(&graph.nodes[graph.root].kind, Kind::Literal(v) if v.to_string() == n.to_string())
        );
    }
}

#[test]
fn checked_width_arithmetic_and_zero_counts() {
    for text in [
        "(concat (_ bv0 4294967295) #b0)",
        "((_ zero_extend 1) (_ bv0 4294967295))",
        "((_ sign_extend 4294967295) #b0)",
        "((_ repeat 2147483648) #b00)",
    ] {
        assert!(matches!(
            read(text),
            Err(Failure::Invalid(Error {
                kind: ErrorKind::WidthOverflow { .. },
                ..
            }))
        ));
    }
    assert!(matches!(
        read("((_ repeat 0) #b1)"),
        Err(Failure::Invalid(Error {
            kind: ErrorKind::InvalidCount { .. },
            ..
        }))
    ));
}

#[test]
fn budget_and_first_middle_final_stop_return_no_partial_graph() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let text = format!("{}true{}", "(not ".repeat(2048), ")".repeat(2048));
    let mut reader = FormReader::new("test.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term");
    };
    let env = Environment::default();
    let polls = Rc::new(Cell::new(0));
    let clock = Rc::clone(&polls);
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        cancellation: None,
    };
    let control = CheckControl::with_test_clock(&limits, move || {
        clock.set(clock.get() + 1);
        Duration::ZERO
    });
    assert_eq!(
        prepare(form, &env, &control, usize::MAX)
            .unwrap()
            .nodes
            .len(),
        2049
    );
    let total = polls.get();
    for at in [1, total / 2, total] {
        let counter = Rc::new(Cell::new(0));
        let clock = Rc::clone(&counter);
        let control = CheckControl::with_test_clock(&limits, move || {
            clock.set(clock.get() + 1);
            if clock.get() >= at {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        assert_eq!(
            prepare(form, &env, &control, usize::MAX),
            Err(Failure::Stopped(StopReason::TimedOut))
        );
    }
    let control = CheckControl::new(&CheckLimits::default());
    for bound in [0, 1, 100, 2048] {
        assert_eq!(
            prepare(form, &env, &control, bound),
            Err(Failure::Incomplete { bound })
        );
    }
    assert_eq!(
        prepare(form, &env, &control, 2049).unwrap().nodes.len(),
        2049
    );
}

#[test]
fn deep_preparation_printing_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            let depth = 200_000;
            for (prefix, leaf) in [("(bvnot ", "#b1"), ("(let ((x #b1)) ", "(concat x x)")] {
                let text = format!("{}{leaf}{}", prefix.repeat(depth), ")".repeat(depth));
                let graph = read(&text).unwrap();
                assert_eq!(graph.nodes.len(), depth + 1);
                let env = Environment::default();
                let control = CheckControl::new(&CheckLimits::default());
                let printed = super::printer::print(&graph, &env, &control, usize::MAX).unwrap();
                assert!(printed.len() < 100 * graph.nodes.len());
                let parsed = term(&printed, &env);
                assert_eq!(parsed.nodes[parsed.root].sort, graph.nodes[graph.root].sort);
                drop(parsed);
                drop(graph);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore]
fn planted_public_admission_is_red() {
    let mut reader = FormReader::new("admission.smt2");
    reader.feed(b"(set-logic QF_BV)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("command");
    };
    let result = crate::command::execute(
        &mut crate::session::Session::new(),
        form.to_sexpr(),
        CheckLimits::default(),
    );
    assert!(result.is_ok(), "planted admission was refused: {result:?}");
}

#[test]
fn generated_reference_terms_match_prepared_printer() {
    for (row, line) in include_str!("../../../tests/fixtures/bv-text/generated.tsv")
        .lines()
        .enumerate()
    {
        let f: Vec<_> = line.split('\t').collect();
        assert_eq!(&f[3..], &["unsat", "unsat"], "row {row}");
        let env = environment(f[0]);
        let graph = term(f[1], &env);
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            super::printer::print(&graph, &env, &control, usize::MAX).unwrap(),
            f[2],
            "row {row}"
        );
        let again = term(f[2], &Environment::default());
        assert_eq!(
            graph.nodes[graph.root].sort, again.nodes[again.root].sort,
            "row {row}"
        );
    }
}

#[test]
fn nullary_definitions_and_identifiers_keep_their_contract() {
    let env = environment("(define-fun one () (_ BitVec 1) #b1)");
    let graph = term("(concat one one)", &env);
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("concat");
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(graph.nodes.len(), 2);
    let graph = read("|true|").unwrap();
    assert_eq!(graph.nodes[graph.root].kind, Kind::Boolean(true));
    for text in [
        "(_ \"bv1\" 8)",
        "(\"bvadd\" #b0 #b0)",
        "((_ \"extract\" 0 0) #b1)",
    ] {
        assert!(matches!(
            read(text),
            Err(Failure::Invalid(Error {
                kind: ErrorKind::OutsideLogic { .. },
                ..
            }))
        ));
    }
}

#[test]
fn literal_radices_preserve_width_and_value() {
    for (text, width, expected) in [
        ("#b1".to_owned(), 1, "1"),
        ("#b01".to_owned(), 2, "1"),
        (format!("#b{}1", "0".repeat(64)), 65, "1"),
        ("#x01".to_owned(), 8, "1"),
        ("#x10000000000000000".to_owned(), 68, "18446744073709551616"),
        ("(_ bv1 1)".to_owned(), 1, "1"),
        (
            "(_ bv18446744073709551616 100)".to_owned(),
            100,
            "18446744073709551616",
        ),
    ] {
        let graph = read(&text).unwrap();
        assert_eq!(graph.nodes[graph.root].sort, Sort::bits(width).unwrap());
        assert!(
            matches!(&graph.nodes[graph.root].kind, Kind::Literal(value) if value.to_string() == expected)
        );
    }
}

#[test]
fn error_payloads_preserve_expected_and_found_types() {
    for (text, expected, found) in [
        ("(not #b0)", ExpectedSort::Bool, Sort::bits(1).unwrap()),
        ("(bvnot true)", ExpectedSort::BitVector, Sort::Bool),
    ] {
        let Err(Failure::Invalid(error)) = read(text) else {
            panic!("sort error");
        };
        assert_eq!(error.kind, ErrorKind::SortMismatch { expected, found });
        assert_eq!((error.span.start, error.span.end), (0, text.len()));
    }
    let Err(Failure::Invalid(error)) = read("(bvadd #b0 #b00)") else {
        panic!("width error");
    };
    assert_eq!(
        error.kind,
        ErrorKind::WidthMismatch {
            expected: 1,
            found: 2
        }
    );
}

#[test]
fn repeated_calls_share_and_application_heads_respect_bindings() {
    let env = environment("(declare-const v (_ BitVec 100))(define-fun f ((p (_ BitVec 100))) (_ BitVec 100) (bvsub p p))");
    let graph = term("(bvadd (f v) (f v))", &env);
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("add");
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(graph.nodes.len(), 3);
    let mut reader = FormReader::new("test.smt2");
    reader.feed(b"(let ((f (_ bv1 100))) (f v))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term");
    };
    let error = prepare(
        form,
        &env,
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
    .unwrap_err();
    assert!(matches!(
        error,
        Failure::Invalid(Error {
            kind: ErrorKind::OutsideLogic { .. },
            ..
        })
    ));
}

#[test]
fn resource_failures_stay_typed_and_invalid_input_keeps_its_message() {
    use crate::check_control::StopReason;
    use crate::elaboration::ElaborateErrorKind;
    use crate::session::UnknownReason;
    let original = crate::reader::SExpr {
        kind: crate::reader::SExprKind::List(Vec::new()),
        span: SourceSpan {
            source: "test.smt2".into(),
            start: 0,
            end: 0,
        },
    };
    let syntax = crate::reader::Syntax::from_tree(&original);
    let root = syntax.root();
    let kind = |failure| public::prepared_failure(root, failure).kind;
    assert_eq!(
        kind(Failure::Stopped(StopReason::TimedOut)),
        ElaborateErrorKind::ResourceLimit(UnknownReason::Stopped(StopReason::TimedOut))
    );
    assert_eq!(
        kind(Failure::Incomplete { bound: 1 }),
        ElaborateErrorKind::ResourceLimit(UnknownReason::IncompleteReasoning)
    );
    let invalid = read("(bvadd #b0)").unwrap_err();
    assert!(matches!(kind(invalid), ElaborateErrorKind::BitVector(_)));
}
