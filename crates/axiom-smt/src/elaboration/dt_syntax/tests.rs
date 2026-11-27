use super::signature::{declare, read_sort};
use super::term::prepare;
use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

fn environment() -> Environment {
    driver::source("(declare-sort U 0)(declare-datatype D ((a) (b (left Bool) (right D))))(declare-const x D)(declare-const u U)(declare-const v U)(declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))").unwrap().0
}

fn term(text: &str, environment: &Environment) -> Result<Prepared, Failure> {
    controlled(
        text,
        environment,
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    )
}

fn controlled(
    text: &str,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<Prepared, Failure> {
    let mut reader = FormReader::new("term.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term")
    };
    prepare(form, environment, control, budget)
}

#[test]
fn quoted_local_names_and_underscore_patterns_keep_symbol_identity() {
    let env = environment();
    for name in ["true", "false", "and", "0", "#b1", ":named", "_"] {
        let graph = term(&format!("(let ((|{name}| a)) |{name}|)"), &env).unwrap();
        assert!(matches!(
            &graph.nodes[graph.root].kind,
            Kind::Constructor { .. }
        ));
    }
    assert!(term("(match x ((a true) ((b |_| tail) |_|)))", &env).is_ok());
}

#[test]
fn ordered_match_and_total_selector_are_preserved() {
    let environment = environment();
    let graph = term("(match x ((whole whole) (a a) ((b p q) q)))", &environment).unwrap();
    let Kind::Match { cases, .. } = &graph.nodes[graph.root].kind else {
        panic!("match")
    };
    assert_eq!(cases.len(), 3);
    assert_eq!(cases[0].constructor, None);
    assert_eq!(cases[1].constructor, Some(0));
    assert_eq!(cases[0].body, cases[0].binders[0]);
    assert_eq!(
        graph.nodes[graph.root].sort,
        graph.nodes[cases[2].body].sort
    );
    let graph = term("(right a)", &environment).unwrap();
    assert!(matches!(
        graph.nodes[graph.root].kind,
        Kind::Selector { field: 1, .. }
    ));
}

#[test]
fn let_bindings_are_parallel_and_shared() {
    let environment = environment();
    let graph = term("(let ((p x)) (let ((p a) (q p)) (= q q)))", &environment).unwrap();
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("equality")
    };
    assert_eq!(arguments[0], arguments[1]);
    assert!(matches!(&graph.nodes[arguments[0]].kind,Kind::Symbol(name) if name=="x"));
}

#[test]
fn explicit_constructor_uses_are_counted_before_sharing() {
    let environment = environment();
    let graph = term("(= a a)", &environment).unwrap();
    assert_eq!(graph.occurrences["constructor"], 2);
    assert_eq!(
        graph
            .nodes
            .iter()
            .filter(|n| matches!(n.kind, Kind::Constructor { .. }))
            .count(),
        1
    );
    let graph = term("(let ((a x)) (= a a))", &environment).unwrap();
    assert!(!graph.occurrences.contains_key("constructor"));
}

#[test]
fn quoted_keywords_remain_symbols_and_local_functions_stay_shadowed() {
    let environment=driver::source("(declare-datatype D (|par| (|let|) (|as| (s D)) (|match| (t D))))(declare-const x D)(declare-fun f (D) D)").unwrap().0;
    for text in ["|par|", "|let|", "(|as| x)", "(|match| x)"] {
        let graph = term(text, &environment).unwrap();
        assert!(matches!(
            graph.nodes[graph.root].kind,
            Kind::Constructor { .. }
        ));
        let control = CheckControl::new(&CheckLimits::default());
        let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
        let again = term(&printed, &environment).unwrap();
        assert!(matches!(
            again.nodes[again.root].kind,
            Kind::Constructor { .. }
        ));
    }
    assert!(
        matches!(term("(let ((f x)) (f x))",&environment),Err(Failure::Invalid(Error {kind:ErrorKind::OutsideLogic {form},..})) if form=="application of bound variable f")
    );
    assert!(
        matches!(term("(match x (((|as| f) (f x)) (z x)))",&environment),Err(Failure::Invalid(Error {kind:ErrorKind::OutsideLogic {form},..})) if form=="application of bound variable f")
    );
}

#[test]
fn declared_symbols_are_resolved_before_other_theory_spellings() {
    let known=driver::source("(declare-datatype D ((zero)(+ (s D))))(declare-const x D)(declare-fun select (D) D)(declare-fun is-zero (D) Bool)").unwrap().0;
    for text in ["(+ x)", "(select x)", "(is-zero x)"] {
        assert!(term(text, &known).is_ok(), "{text}");
    }
    let environment = environment();
    assert!(
        matches!(term("(is-a x)",&environment),Err(Failure::Invalid(Error {kind:ErrorKind::OutsideLogic {form},..})) if form=="legacy tester is-c")
    );
}

#[test]
fn sort_and_function_names_are_independent() {
    let control = CheckControl::new(&CheckLimits::default());
    for (declarations, text, expected) in [
        ("(declare-datatype D ((D)))", "D", "D"),
        ("(declare-sort U 0)(declare-datatype D ((U)))", "U", "D"),
        (
            "(declare-sort U 0)(declare-datatype D ((d (U Bool))))",
            "(U (d true))",
            "Bool",
        ),
        (
            "(declare-const D Bool)(declare-datatype D ((d)))",
            "D",
            "Bool",
        ),
        (
            "(declare-sort F 0)(declare-fun F (Bool) Bool)",
            "(F true)",
            "Bool",
        ),
        ("(declare-datatype D ((Bool)))", "Bool", "D"),
        ("(declare-datatype true ((d)))", "d", "true"),
        ("(declare-const Bool Bool)", "Bool", "Bool"),
        ("(declare-datatypes ((D 0)(E 0)) (((E)) ((D))))", "D", "E"),
        ("", "(let ((Bool true)) Bool)", "Bool"),
        ("(declare-sort U 0)(declare-const u U)(declare-datatype L (par (Bool) ((box (value Bool)))))", "(value (box u))", "U"),
        ("(declare-datatype L (par (Int) ((box (value Int)))))", "(value (box true))", "Bool"),
    ] {
        let environment = driver::source(declarations).unwrap().0;
        let graph = term(text, &environment).unwrap();
        assert_eq!(
            printer::sort(
                graph.nodes[graph.root].sort,
                &graph.sorts,
                &environment.signature,
                &control,
                usize::MAX
            )
            .unwrap(),
            expected
        );
        let printed = printer::signature(&environment, &control, usize::MAX).unwrap();
        assert_eq!(
            driver::source(&printed).unwrap().0.signature,
            environment.signature
        );
        let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
        let again = term(&printed, &environment).unwrap();
        assert_eq!(
            printer::sort(
                again.nodes[again.root].sort,
                &again.sorts,
                &environment.signature,
                &control,
                usize::MAX
            )
            .unwrap(),
            expected
        );
    }
}

#[test]
fn duplicate_names_within_a_namespace_remain_refused() {
    for (source, name) in [
        ("(declare-datatype D ((d)))(declare-datatype D ((e)))", "D"),
        ("(declare-sort D 0)(declare-datatype D ((d)))", "D"),
        ("(declare-fun c () Bool)(declare-datatype D ((c)))", "c"),
        (
            "(declare-fun s (Bool) Bool)(declare-datatype D ((d (s Bool))))",
            "s",
        ),
        ("(define-fun c () Bool true)(declare-datatype D ((c)))", "c"),
        ("(declare-datatypes ((D 0)(E 0)) (((c)) ((c))))", "c"),
        (
            "(declare-datatypes ((D 0)(E 0)) (((d (s Bool))) ((e (s Bool)))))",
            "s",
        ),
        ("(declare-datatype D ((c)))(declare-fun c () Bool)", "c"),
    ] {
        let Err(Failure::Invalid(error)) = driver::source(source) else {
            panic!("duplicate {name}")
        };
        assert_eq!(error.kind, ErrorKind::DuplicateName(name.into()));
        assert_eq!(&source[error.span.start..error.span.end], name);
        assert_eq!(error.span.source.as_ref(), "datatype.smt2");
    }
}

#[test]
fn parameters_and_definition_calls_are_shared() {
    let environment=driver::source("(declare-datatype D ((a) (b (s D))))(declare-const x D)(define-fun id ((p D)) D (let ((q p)) q))").unwrap().0;
    let graph = term("(= (id x) (id x))", &environment).unwrap();
    let Kind::Apply { arguments, .. } = &graph.nodes[graph.root].kind else {
        panic!("equality")
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(
        graph
            .nodes
            .iter()
            .filter(|n| matches!(n.kind, Kind::Call { .. }))
            .count(),
        1
    );
}

#[test]
fn printer_round_trips_signature_and_nested_matches() {
    let environment = environment();
    let control = CheckControl::new(&CheckLimits::default());
    let text = printer::signature(&environment, &control, usize::MAX).unwrap();
    let again = driver::source(&text).unwrap().0;
    assert_eq!(environment.signature, again.signature);
    let graph = term(
        "(let ((p (b true x))) (match p ((a a) ((b q r) (match r ((a p) ((b q r) r)))))))",
        &environment,
    )
    .unwrap();
    let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
    let again = term(&printed, &environment).unwrap();
    assert_eq!(
        graph.sorts.nodes[graph.nodes[graph.root].sort],
        again.sorts.nodes[again.nodes[again.root].sort]
    );
}

fn tag(kind: &ErrorKind) -> &'static str {
    match kind {
        ErrorKind::UnknownSymbol(_) => "UnknownSymbol",
        ErrorKind::UnknownSort(_) => "UnknownSort",
        ErrorKind::SortArity { .. } => "SortArity",
        ErrorKind::Arity { .. } => "Arity",
        ErrorKind::SortMismatch { .. } => "SortMismatch",
        ErrorKind::DuplicateName(_) => "DuplicateName",
        ErrorKind::DuplicateParameter(_) => "DuplicateParameter",
        ErrorKind::ParameterShadowsHead(_) => "ParameterShadowsHead",
        ErrorKind::AmbiguousConstructor(_) => "AmbiguousConstructor",
        ErrorKind::WrongConstructor { .. } => "WrongConstructor",
        ErrorKind::BinderCount { .. } => "BinderCount",
        ErrorKind::DuplicateBinder(_) => "DuplicateBinder",
        ErrorKind::NonExhaustive(_) => "NonExhaustive",
        ErrorKind::BranchSortMismatch { .. } => "BranchSortMismatch",
        ErrorKind::NotWellFounded(_) => "NotWellFounded",
        ErrorKind::OutsideLogic { .. } => "OutsideLogic",
    }
}

#[test]
fn malformed_table_has_typed_errors_and_exact_spans() {
    let rows = include_str!("../../../tests/fixtures/dt-text/malformed.tsv");
    let mut failures = Vec::new();
    let mut count = 0;
    for row in rows.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<_> = row.split('\t').collect();
        let start = cols[2].parse::<usize>().unwrap();
        let end = cols[3].parse::<usize>().unwrap();
        match driver::source(cols[4]) {
            Err(Failure::Invalid(error)) => {
                if tag(&error.kind) != cols[1] || error.span.start != start || error.span.end != end
                {
                    failures.push(format!(
                        "{} expected {} {start}..{end}, got {:?} {}..{}",
                        cols[0], cols[1], error.kind, error.span.start, error.span.end
                    ));
                }
                assert_eq!(error.span.source.as_ref(), "datatype.smt2");
            }
            result => failures.push(format!("{} expected error, got {result:?}", cols[0])),
        }
        count += 1;
    }
    assert_eq!(count, 96);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn hand_vocabulary_table_asserts_every_result_sort() {
    let control = CheckControl::new(&CheckLimits::default());
    let rows = include_str!("../../../tests/fixtures/dt-text/valid.tsv");
    let mut count = 0;
    for row in rows.lines().filter(|l| !l.starts_with('#')) {
        let cols: Vec<_> = row.split('\t').collect();
        let environment = driver::source(cols[1]).unwrap().0;
        let graph = term(cols[2], &environment).unwrap();
        let result = printer::sort(
            graph.nodes[graph.root].sort,
            &graph.sorts,
            &environment.signature,
            &control,
            usize::MAX,
        )
        .unwrap();
        assert_eq!(result.replace('|', ""), cols[0], "{}", cols[2]);
        let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
        let again = term(&printed, &environment).unwrap();
        assert_eq!(
            printer::sort(
                again.nodes[again.root].sort,
                &again.sorts,
                &environment.signature,
                &control,
                usize::MAX
            )
            .unwrap(),
            result
        );
        count += 1;
    }
    assert_eq!(count, 69);
}

#[test]
fn stopped_group_at_first_middle_and_last_poll_is_not_visible() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let text = format!(
        "(declare-datatypes ({}) ({}))",
        (0..2000).map(|i| format!("(D{i} 0)")).collect::<String>(),
        (0..2000).map(|i| format!("((c{i}))")).collect::<String>()
    );
    let mut reader = FormReader::new("group.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("group")
    };
    let environment = Environment::default();
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                Duration::ZERO
            }
        },
    );
    declare(form, &environment, Logic::Dt, &control, usize::MAX).unwrap();
    let total = polls.get();
    assert!(total > 3);
    for limit in [0, total / 2, total - 1] {
        let polls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            {
                let polls = Rc::clone(&polls);
                move || {
                    let n = polls.get();
                    polls.set(n + 1);
                    if n >= limit {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        let mut after = environment.clone();
        assert_eq!(
            driver::command(
                form,
                &mut after,
                &mut Logic::Dt,
                &mut driver::Census::default(),
                &control,
                usize::MAX
            ),
            Err(Failure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(after, environment);
        assert_eq!(polls.get(), limit + 1);
    }
}

#[test]
fn public_routes_keep_datatype_forms_dormant() {
    use crate::command::{execute, CommandErrorKind};
    use crate::reader::SExprReader;
    use crate::session::Session;
    let mut session = Session::new();
    for text in [
        "(set-logic QF_DT)",
        "(set-logic QF_UFDT)",
        "(declare-datatypes ((D 0)) (((a))))",
        "(declare-datatype D ((a)))",
        "(assert (match true ((x x))))",
        "(assert ((_ is c) true))",
    ] {
        let mut reader = SExprReader::new("public.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("command")
        };
        let before = session.stats();
        let error = execute(&mut session, form, CheckLimits::default()).unwrap_err();
        if text.starts_with("(set-logic") {
            assert!(matches!(error.kind, CommandErrorKind::UnsupportedLogic(_)));
        }
        assert_eq!(session.stats(), before);
    }
}

#[test]
fn failed_groups_leave_the_environment_equal() {
    let environment = environment();
    let control = CheckControl::new(&CheckLimits::default());
    for bodies in [
        "(((new (s Missing))) ((m)) ((n)))",
        "(((new)) ((m (s Missing))) ((n)))",
        "(((new)) ((m)) ((n (s Missing))))",
    ] {
        let text = format!("(declare-datatypes ((N 0)(M 0)(Z 0)) {bodies})");
        let mut reader = FormReader::new("group.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("group")
        };
        let mut after = environment.clone();
        let result = driver::command(
            form,
            &mut after,
            &mut Logic::UfDt,
            &mut driver::Census::default(),
            &control,
            usize::MAX,
        );
        assert!(matches!(
            result,
            Err(Failure::Invalid(Error {
                kind: ErrorKind::UnknownSort(_),
                ..
            }))
        ));
        assert_eq!(after, environment);
    }
}

#[test]
fn ordered_instances_are_interned_on_demand() {
    let environment=driver::source("(declare-sort A 0)(declare-sort B 0)(declare-datatypes ((Pair 2)) ((par (X Y) ((pair (left X)(right Y))))))").unwrap().0;
    assert_eq!(environment.sorts.nodes.len(), 1);
    let control = CheckControl::new(&CheckLimits::default());
    let mut reader = FormReader::new("sort.smt2");
    reader.feed(b"(Pair A B)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("sort")
    };
    let (first, sorts) = read_sort(form, &environment, &control, usize::MAX).unwrap();
    let mut staged = environment.clone();
    staged.sorts = sorts;
    let (same, sorts) = read_sort(form, &staged, &control, usize::MAX).unwrap();
    assert_eq!(same, first);
    assert_eq!(sorts, staged.sorts);
    reader = FormReader::new("sort.smt2");
    reader.feed(b"(Pair B A)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("sort")
    };
    let (second, sorts) = read_sort(form, &staged, &control, usize::MAX).unwrap();
    assert_ne!(first, second);
    assert_eq!(sorts.nodes.len(), 5);
}

#[test]
fn ascription_is_exact_and_required_for_nullary_parameters() {
    let environment = environment();
    for text in ["(as nil (List Bool))", "(cons true (as nil (List Bool)))"] {
        let graph = term(text, &environment).unwrap();
        let SortKind::Instance { arguments, .. } = &graph.sorts.nodes[graph.nodes[graph.root].sort]
        else {
            panic!("instance")
        };
        assert_eq!(arguments.as_ref(), &[BOOL]);
    }
    assert!(matches!(
        term("nil", &environment),
        Err(Failure::Invalid(Error {
            kind: ErrorKind::AmbiguousConstructor(_),
            ..
        }))
    ));
}

#[test]
fn cases_are_exhaustive_and_binders_do_not_escape() {
    let environment = environment();
    assert!(
        matches!(term("(match x ((a true)))",&environment),Err(Failure::Invalid(Error {kind:ErrorKind::NonExhaustive(name),..})) if name=="b")
    );
    assert!(
        matches!(term("(match x (((b z w) true)(a z)))",&environment),Err(Failure::Invalid(Error {kind:ErrorKind::UnknownSymbol(name),..})) if name=="z")
    );
    let graph = term("(match x (((b z w) (= w w))(a true)))", &environment).unwrap();
    let Kind::Match { cases, .. } = &graph.nodes[graph.root].kind else {
        panic!("match")
    };
    let Kind::Apply { arguments, .. } = &graph.nodes[cases[0].body].kind else {
        panic!("equality")
    };
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(arguments[0], cases[0].binders[1]);
}

#[test]
fn well_foundedness_is_a_least_fixed_point() {
    for text in [
        "(declare-datatype D ((d (s D))))",
        "(declare-datatypes ((D 0)(E 0)) (((d (s E))) ((e (t D)))))",
    ] {
        assert!(matches!(
            driver::source(text),
            Err(Failure::Invalid(Error {
                kind: ErrorKind::NotWellFounded(_),
                ..
            }))
        ));
    }
    let (environment,_,_)=driver::source("(declare-datatypes ((A 0)(B 1)(C 2)) (((a (ab (B Bool)))) (par (T) ((b (bc (C T Bool))))) (par (X Y) ((c)(next (ca A))))))").unwrap();
    assert_eq!(environment.signature.groups[0].len(), 3);
    assert_eq!(environment.sorts.nodes.len(), 1);
}

#[test]
fn stop_at_first_middle_and_last_poll_returns_nothing() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let environment = environment();
    let text = format!("{}a{}", "(b true ".repeat(2000), ")".repeat(2000));
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                Duration::ZERO
            }
        },
    );
    controlled(&text, &environment, &control, usize::MAX).unwrap();
    let total = polls.get();
    assert!(total > 3);
    for limit in [0, total / 2, total - 1] {
        let polls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            {
                let polls = Rc::clone(&polls);
                move || {
                    let n = polls.get();
                    polls.set(n + 1);
                    if n >= limit {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            controlled(&text, &environment, &control, usize::MAX),
            Err(Failure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(polls.get(), limit + 1);
    }
}

#[test]
fn budget_returns_incomplete_without_a_graph_or_signature() {
    let environment = environment();
    let control = CheckControl::new(&CheckLimits::default());
    for bound in [0, 1, 2] {
        assert_eq!(
            controlled("(b true (b false x))", &environment, &control, bound),
            Err(Failure::Incomplete { bound })
        );
    }
    let mut reader = FormReader::new("group.smt2");
    reader.feed(b"(declare-datatype New ((new)))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("group")
    };
    assert_eq!(
        declare(form, &environment, Logic::Dt, &control, 0),
        Err(Failure::Incomplete { bound: 0 })
    );
}

#[test]
fn deep_terms_sorts_and_drops_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let environment = environment();
            let text = format!("{}a{}", "(b true ".repeat(200_000), ")".repeat(200_000));
            let graph = term(&text, &environment).unwrap();
            assert_eq!(graph.nodes.len(), 200_002);
            let control = CheckControl::new(&CheckLimits::default());
            let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
            assert!(printed.len() > text.len());
            drop(graph);
            drop(printed);
            let text = format!("{}Bool{}", "(List ".repeat(200_000), ")".repeat(200_000));
            let mut reader = FormReader::new("sort.smt2");
            reader.feed(text.as_bytes()).unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("sort")
            };
            let (sort, sorts) = read_sort(form, &environment, &control, usize::MAX).unwrap();
            assert_eq!(sorts.nodes.len(), environment.sorts.nodes.len() + 200_000);
            let printed =
                printer::sort(sort, &sorts, &environment.signature, &control, usize::MAX).unwrap();
            assert_eq!(printed, text);
            drop(sorts);
            drop(printed);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn twenty_thousand_matches_and_two_thousand_heads_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let environment = environment();
            let text = format!(
                "{}x{}",
                "(match x ((z ".repeat(20_000),
                ")))".repeat(20_000)
            );
            let graph = term(&text, &environment).unwrap();
            assert_eq!(
                graph
                    .nodes
                    .iter()
                    .filter(|n| matches!(n.kind, Kind::Match { .. }))
                    .count(),
                20_000
            );
            let control = CheckControl::new(&CheckLimits::default());
            let printed = printer::print(&graph, &environment, &control, usize::MAX).unwrap();
            let again = term(&printed, &environment).unwrap();
            assert_eq!(
                again
                    .nodes
                    .iter()
                    .filter(|n| matches!(n.kind, Kind::Match { .. }))
                    .count(),
                20_000
            );
            let heads = (0..2000).map(|i| format!("(D{i} 0)")).collect::<String>();
            let bodies = (0..2000)
                .map(|i| {
                    format!(
                        "({}(c{i} (s{i} D{})))",
                        if i == 1999 { "(base)" } else { "" },
                        (i + 1) % 2000
                    )
                })
                .collect::<String>();
            let (environment, _, _) =
                driver::source(&format!("(declare-datatypes ({heads}) ({bodies}))")).unwrap();
            assert_eq!(environment.signature.heads.len(), 2000);
            let printed = printer::signature(&environment, &control, usize::MAX).unwrap();
            let again = driver::source(&printed).unwrap().0;
            assert_eq!(again.signature, environment.signature);
        })
        .unwrap()
        .join()
        .unwrap();
}
