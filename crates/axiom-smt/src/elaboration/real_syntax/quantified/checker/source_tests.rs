use super::*;

#[test]
fn shared_alias_and_definition_expansion_obey_the_source_budget() {
    let mut body = "(<= v29 0)".to_owned();
    for index in (0..30).rev() {
        let previous = if index == 0 {
            "x".to_owned()
        } else {
            format!("v{}", index - 1)
        };
        body = format!("(let ((v{index} (+ {previous} {previous}))) {body})");
    }
    let aliases = format!("(set-logic QF_NIA)(assert (forall ((x Int)) {body}))");
    let mut definitions = "(set-logic QF_NIA)".to_owned();
    for index in 0..30 {
        let body = if index == 0 {
            "(+ x x)".to_owned()
        } else {
            format!("(+ (f{} x) (f{} x))", index - 1, index - 1)
        };
        definitions.push_str(&format!("(define-fun f{index} ((x Int)) Int {body})"));
    }
    definitions.push_str("(assert (forall ((x Int)) (<= (f29 x) 0)))");
    for source in [aliases, definitions] {
        let parent = control();
        let child = parent.within_work(NODE_BUDGET);
        let parsed =
            pipe::read_integer(&mut source.as_bytes(), &child, RealSyntaxLogic::QfNia).unwrap();
        assert!(source::read_elimination(
            &parsed.forms()[0],
            parsed.environment(),
            &|id| Ok(format!("v{id}")),
            &child
        )
        .is_err());
        assert!(parent.poll().is_ok());
    }
}

fn control() -> CheckControl {
    CheckControl::new(&crate::query::CheckLimits::default())
}

fn capture(body: &str, logic: &str) -> Transport {
    let sort = if logic == "LRA" || logic == "UFLRA" {
        "Real"
    } else {
        "Int"
    };
    let functions = if logic.starts_with("UF") {
        format!("(declare-fun f ({sort}) {sort})(declare-fun g ({sort}) {sort})")
    } else {
        String::new()
    };
    let source = format!(
        "(set-logic QF_{logic}){functions}(declare-const a {sort})(declare-const b {sort})(declare-const p Bool)(declare-const q Bool){body}"
    );
    Transport::capture(&source, sort == "Int", &control())
        .unwrap_or_else(|e| panic!("{source}: {e}"))
}

#[test]
fn parsed_originals_bind_every_supported_operator_and_scope() {
    for logic in ["LIA", "LRA", "UFLIA", "UFLRA", "UFIDL"] {
        for body in [
            "(assert (forall ((x Int)) true))",
            "(assert (forall ((x Int) (y Int)) (exists ((z Int)) (and (<= x y z) (>= z y x) (< x y z) (> z y x)))))",
            "(assert (forall ((x Int)) (and (not p) (or p q) (xor p q) (=> p q) (= x a) (distinct x a b) (= (ite p x a) b))))",
            "(assert (forall ((x Int)) (= (+ x a b) (- x a b))))",
            "(assert (forall ((x Int)) (= (* 2 x) (- (abs a)))))",
            "(assert (forall ((x Int)) (let ((v x)) (forall ((x Int)) (= v x)))))",
            "(assert (forall ((x Int)) (let ((x a) (v x)) (let ((x b)) (= v x)))))",
            "(define-fun c () Int 123)(define-fun m ((v Int)) Bool (forall ((x Int)) (= v (+ x c))))(assert (forall ((x Int)) (and (m x) (m x))))",
            "(assert (! (forall ((x Int)) (<= x a)) :named premise))",
            "(assert (forall ((p Bool)) (exists ((q Bool)) (=> p q))))",
        ] {
            if body.contains("abs") && (logic.ends_with("LRA") || logic == "UFIDL") {
                continue;
            }
            if logic == "UFIDL" && body.contains("(+ x a b)") {
                continue;
            }
            let body = if logic.ends_with("LRA") {
                body.replace("Int", "Real")
            } else {
                body.to_string()
            };
            let transport = capture(&body, logic);
            bind_originals(&transport, &control()).unwrap_or_else(|e| panic!("{logic} {body}: {e}"));
        }
        if logic.starts_with("UF") {
            let body = "(assert (forall ((x Int)) (= (f x) (g a))))";
            let body = if logic.ends_with("LRA") {
                body.replace("Int", "Real")
            } else {
                body.to_string()
            };
            bind_originals(&capture(&body, logic), &control()).unwrap();
        }
    }
    bind_originals(
        &capture(
            "(assert (forall ((x Real)) (= (/ x 2.50) (- 0.125))))",
            "LRA",
        ),
        &control(),
    )
    .unwrap();
    let source = "(set-logic QF_UFLIA)(declare-sort U 0)(declare-fun f (U) Int)(assert (forall ((x U)) (= (f x) 1)))";
    bind_originals(
        &Transport::capture(source, true, &control()).unwrap(),
        &control(),
    )
    .unwrap();
    for source in [
        "(set-logic QF_LIA)(declare-const a Int)(assert (forall ((x Int)) (> (as a Int) (as a Int))))",
        "(set-logic QF_UFLIA)(declare-fun f (Int) Int)(assert (forall ((x Int)) (= ((as f Int) x) (f x))))",
        "(set-logic QF_UFLIA)(declare-fun |forall| (Int) Bool)(assert (forall ((x Int)) (and (|forall| x) (not (|forall| x)))))",
    ] {
        bind_originals(&Transport::capture(source, true, &control()).unwrap(), &control()).unwrap();
    }
}

#[test]
fn parsed_originals_reject_changed_nodes_and_root_lists() {
    let mut rejected = 0;
    let pairs = [
        ("(<= x a)", "(< x a)"),
        ("(>= x a)", "(> x a)"),
        ("(<= x a)", "(>= x a)"),
        ("(< x a)", "(< a x)"),
        ("(= x 12)", "(= x 13)"),
        ("(and (< x a) p)", "(< x a)"),
        ("(and p q)", "(or p q)"),
        ("(=> p q)", "(=> q p)"),
        ("(xor p q)", "(= p q)"),
        ("(not p)", "p"),
        ("(= (+ x a) b)", "(= (- x a) b)"),
        ("(< (- x a) 0)", "(< (- a x) 0)"),
        ("(= (+ x 1) a)", "(= (- x 1) a)"),
        ("(= (- x a b) 0)", "(= (- x (- a b)) 0)"),
        ("(= (* 2 x) a)", "(= (* 3 x) a)"),
        ("(= (- x) a)", "(= x a)"),
        ("(= (+ x a b) 0)", "(= (+ x a) 0)"),
        ("(= (ite p x a) b)", "(= (ite p a x) b)"),
        ("(distinct x a b)", "(distinct x a)"),
        ("(< x a b)", "(< x a)"),
        ("(= x a)", "(= x b)"),
        ("(forall ((y Int)) (< x y))", "(forall ((x Int)) (< x x))"),
        ("(exists ((y Int)) (< x y))", "(forall ((y Int)) (< x y))"),
    ];
    for logic in ["LIA", "LRA", "UFLIA", "UFLRA", "UFIDL"] {
        for (source, changed) in pairs {
            if logic == "UFIDL"
                && [
                    "(*",
                    "(- x a b)",
                    "(+ x a b)",
                    "(= (+ x a) b)",
                    "(= (- x) a)",
                ]
                .iter()
                .any(|form| source.contains(form))
            {
                continue;
            }
            let original = format!("(assert (forall ((x Int)) {source}))");
            let changed = format!("(assert (forall ((x Int)) {changed}))");
            let (original, changed) = if logic.ends_with("LRA") {
                (
                    original.replace("Int", "Real"),
                    changed.replace("Int", "Real"),
                )
            } else {
                (original, changed)
            };
            let mut altered = capture(&changed, logic);
            bind_originals(&altered, &control()).unwrap();
            altered.parsed = capture(&original, logic).parsed;
            assert!(
                bind_originals(&altered, &control()).is_err(),
                "{logic} {source} / {changed}"
            );
            rejected += 1;
        }
        for (original, changed) in [
            ("(assert p)(assert q)", "(assert q)(assert p)"),
            ("(assert p)(assert q)", "(assert p)"),
        ] {
            let mut altered = capture(changed, logic);
            altered.parsed = capture(original, logic).parsed;
            assert!(bind_originals(&altered, &control()).is_err());
            rejected += 1;
        }
        if logic.starts_with("UF") {
            let original = "(assert (forall ((x Int)) (= (f x) a)))";
            let changed = original.replace("(f x)", "(g x)");
            let (original, changed) = if logic.ends_with("LRA") {
                (
                    original.replace("Int", "Real"),
                    changed.replace("Int", "Real"),
                )
            } else {
                (original.to_string(), changed)
            };
            let mut altered = capture(&changed, logic);
            altered.parsed = capture(&original, logic).parsed;
            assert!(bind_originals(&altered, &control()).is_err());
            rejected += 1;
        }
    }
    println!("changed node and root bindings rejected {rejected}");
}

#[test]
fn parsed_originals_reject_changed_numeral_and_binder_sorts() {
    let integer = "(assert (forall ((x Int)) (= x 1)))";
    let real = integer.replace("Int", "Real");
    let mut altered = capture(&real, "LRA");
    altered.parsed = capture(integer, "LIA").parsed;
    assert!(bind_originals(&altered, &control()).is_err());
    let mut altered = capture("(assert (forall ((x Bool)) p))", "LIA");
    altered.parsed = capture("(assert (forall ((x Int)) p))", "LIA").parsed;
    assert!(bind_originals(&altered, &control()).is_err());
    let mut altered = capture(integer, "LIA");
    for node in &mut altered.graphs[0].nodes {
        if let Node::IntegerLiteral { value, .. } = node {
            *node = Node::Literal {
                value: crate::exact::ExactRational::from_integer(value.clone()),
                spelling: "1".into(),
            };
            break;
        }
    }
    assert!(bind_originals(&altered, &control()).is_err());
}

#[test]
fn independent_ground_reader_rejects_changed_arithmetic() {
    let original = capture("(assert (<= a 12))", "LIA");
    let graph = &original.graphs[0];
    let expected = prepared(
        graph,
        graph.root,
        &[],
        0,
        &|i| Ok(format!("s{i}")),
        &control(),
        0,
    )
    .unwrap();
    let read = |source: &str| {
        let parsed =
            pipe::read_integer(&mut source.as_bytes(), &control(), RealSyntaxLogic::QfLia).unwrap();
        source::read(
            &parsed.forms()[0],
            parsed.environment(),
            &|i| Ok(format!("s{i}")),
            &control(),
        )
    };
    assert_eq!(
        read("(declare-const a Int)(assert (<= a 12))").unwrap(),
        expected
    );
    assert_ne!(
        read("(declare-const a Int)(assert (< a 12))").unwrap(),
        expected
    );
    assert_ne!(
        read("(declare-const a Int)(assert (<= a 13))").unwrap(),
        expected
    );
}

#[test]
fn independent_source_reader_refuses_ill_sorted_or_open_syntax_and_stops() {
    for body in [
        "(forall ((x Real)) true)",
        "(forall ((x Missing)) true)",
        "(forall ((x Int) (x Int)) true)",
        "(forall () true)",
        "(forall ((x Int)) 1)",
        "(forall ((x Int)) (x 1))",
        "(let ((x 1) (x 2)) true)",
        "(let ((x y)) true)",
        "(ite true 1)",
        "(= 1 true)",
        "(+ 1 true)",
        "(f true)",
        "(f 1 2)",
        "f",
        "missing",
        "(div 1 2)",
    ] {
        let source = format!("(set-logic QF_UFLIA)(declare-fun f (Int) Int)(assert {body})");
        let parsed =
            pipe::read_integer(&mut source.as_bytes(), &control(), RealSyntaxLogic::QfUflia)
                .unwrap();
        assert!(
            source::read(
                &parsed.forms()[0],
                parsed.environment(),
                &|i| Ok(format!("s{i}")),
                &control()
            )
            .is_err(),
            "{body}"
        );
    }
    let transport = capture("(assert (forall ((x Int)) (= x a)))", "LIA");
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&crate::query::CheckLimits {
        cancellation: Some(cancellation),
        ..crate::query::CheckLimits::default()
    });
    assert!(bind_originals(&transport, &stopped).is_err());
}

#[test]
fn numeric_tokens_never_resolve_to_quoted_binder_names() {
    for (logic, sort, numeral) in [("LIA", "Int", "1"), ("LRA", "Real", "1.25")] {
        let body =
            format!("(assert (exists ((|{numeral}| {sort})) (distinct {numeral} |{numeral}|)))");
        let transport = capture(&body, logic);
        bind_originals(&transport, &control()).unwrap();
    }
}

#[test]
fn source_symbol_positions_reject_literal_tokens() {
    let source = "(declare-fun f (Int) Int)";
    let parsed =
        pipe::read_integer(&mut source.as_bytes(), &control(), RealSyntaxLogic::QfUflia).unwrap();
    for body in [
        "((as 1 Int) 1)",
        "((|as| f Int) 1)",
        "(as 1 Int)",
        "(exists ((1 Int)) true)",
        "(exists ((x \"Int\")) true)",
        "((as f \"Int\") 1)",
        "(let ((1 0)) true)",
        "(let ((:name 0)) true)",
    ] {
        let mut reader = crate::reader::FormReader::new("source");
        reader.feed(body.as_bytes()).unwrap();
        reader.finish();
        let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("form")
        };
        assert!(
            source::read(
                &form.to_sexpr(),
                parsed.environment(),
                &|i| Ok(format!("s{i}")),
                &control()
            )
            .is_err(),
            "{body}"
        );
    }
}
