use axiom_smt::definition::{define_fun, DefinitionErrorKind, TemplateOperator};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{Session, SessionError};
use axiom_smt::term::{Arity, Operator};

fn form(source: &str) -> SExpr {
    let mut reader = SExprReader::new("definitions.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected a form, got {other:?}"),
    }
}

#[test]
fn parameters_shadow_builtin_symbol_spellings() {
    for name in ["true", "false", "not", "and", "0", "#x01", ":named", "let"] {
        let mut session = Session::new();
        let id = define_fun(
            &mut session,
            form(&format!("(define-fun f ((|{name}| Bool)) Bool |{name}|)")),
        )
        .unwrap();
        let definition = session.definition(id).unwrap();
        assert!(matches!(
            definition.template.nodes[definition.template.root].operator,
            TemplateOperator::Parameter(0)
        ));
    }
}

#[test]
fn typed_templates_capture_symbols_sorts_and_source_without_native_terms() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    let a = session.declare("a", &[], sort).unwrap();
    let g = session.declare("g", &[sort], sort).unwrap();
    let p = session.declare("p", &[sort], session.bool_sort()).unwrap();
    let first = define_fun(
        &mut session,
        form("(define-fun neg ((x Bool)) Bool (not x))"),
    )
    .unwrap();
    let second = define_fun(
        &mut session,
        form("(define-fun test ((x S) (flag Bool)) Bool (and (p (g x)) (neg flag)))"),
    )
    .unwrap();
    let constant = define_fun(&mut session, form("(define-fun c () S a)")).unwrap();

    let definition = session.definition(second).unwrap();
    assert_eq!(definition.name, "test");
    assert_eq!(
        definition
            .parameters
            .iter()
            .map(|formal| formal.sort)
            .collect::<Vec<_>>(),
        vec![sort, session.bool_sort()]
    );
    assert_eq!(definition.result, session.bool_sort());
    assert!(definition
        .template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Declaration(g)));
    assert!(definition
        .template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Declaration(p)));
    assert!(definition
        .template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Definition(first)));
    assert!(definition
        .template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Parameter(0)));
    assert!(definition
        .template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Parameter(1)));
    assert_eq!(
        definition.template.nodes[definition.template.root].sort,
        session.bool_sort()
    );
    assert_eq!(definition.original.span.source.as_ref(), "definitions.smt2");
    assert_eq!(
        session.definition(constant).unwrap().template.nodes[0].operator,
        TemplateOperator::Declaration(a)
    );
    assert_eq!(session.stats().storage.live_terms, 0);
    assert_eq!(session.stats().active_declarations, 3);
    assert_eq!(session.stats().active_definitions, 3);
}

#[test]
fn formals_shadow_user_functions_and_let_rhs_resolve_in_outer_environment() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let x = session.declare("x", &[], boolean).unwrap();
    let user_function = session.declare("user", &[boolean], boolean).unwrap();
    let prior = define_fun(&mut session, form("(define-fun earlier ((z Bool)) Bool z)")).unwrap();
    let shadow = define_fun(
        &mut session,
        form("(define-fun shadow ((user Bool) (earlier Bool)) Bool (and user earlier))"),
    )
    .unwrap();
    let nodes = &session.definition(shadow).unwrap().template.nodes;
    assert!(nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Parameter(0)));
    assert!(nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Parameter(1)));
    assert!(!nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Declaration(user_function)));
    assert!(!nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Definition(prior)));

    let parallel = define_fun(
        &mut session,
        form("(define-fun parallel ((flag Bool)) Bool (let ((x (not flag)) (y x)) (and x y)))"),
    )
    .unwrap();
    let definition = session.definition(parallel).unwrap();
    let template = &definition.template;
    assert_eq!(template.bindings.len(), 2);
    assert!(template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Declaration(x)));
    let y_rhs = template.bindings[1].value;
    assert_eq!(
        template.nodes[y_rhs].operator,
        TemplateOperator::Declaration(x)
    );
    assert!(template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Binding(0)));
    assert!(template
        .nodes
        .iter()
        .any(|node| node.operator == TemplateOperator::Binding(1)));
}

#[test]
fn quoted_core_forms_match_simple_core_and_core_names_cannot_be_redeclared() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    for name in ["true", "false", "not", "and", "=", "ite"] {
        let before = session.stats();
        let generation = session.query_generation();
        assert_eq!(
            session.declare(name, &[], boolean),
            Err(SessionError::DuplicateDeclaration(name.to_owned()))
        );
        let source = format!("(define-fun |{name}| () Bool true)");
        let error = define_fun(&mut session, form(&source)).unwrap_err();
        assert_eq!(
            error.kind,
            DefinitionErrorKind::Session(SessionError::DuplicateDeclaration(name.to_owned()))
        );
        assert_eq!(session.stats(), before);
        assert_eq!(session.query_generation(), generation);
    }
    let plain = define_fun(
        &mut session,
        form("(define-fun plain ((x Bool)) Bool (and (not x) true))"),
    )
    .unwrap();
    let quoted = define_fun(
        &mut session,
        form("(define-fun quoted ((x Bool)) Bool (|and| (|not| x) |true|))"),
    )
    .unwrap();
    let plain_nodes = &session.definition(plain).unwrap().template.nodes;
    let quoted_nodes = &session.definition(quoted).unwrap().template.nodes;
    assert_eq!(
        plain_nodes
            .iter()
            .map(|node| (node.operator, node.sort))
            .collect::<Vec<_>>(),
        quoted_nodes
            .iter()
            .map(|node| (node.operator, node.sort))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        quoted_nodes[quoted_nodes.len() - 1].operator,
        TemplateOperator::Core(Operator::And)
    );
}

#[test]
fn malformed_unsupported_recursive_and_late_errors_are_located_and_atomic() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    session.declare("g", &[boolean], boolean).unwrap();
    let sort = session.declare_sort("S").unwrap();
    session.declare("c", &[], sort).unwrap();
    let cases = [
        (
            "(define-fun f ((x Bool)) Bool (and true missing))",
            DefinitionErrorKind::UnknownSymbol(String::from("missing")),
        ),
        (
            "(define-fun f ((x Bool)) Bool (not (g x true)))",
            DefinitionErrorKind::Arity {
                expected: Arity::Exact(1),
                actual: 2,
            },
        ),
        (
            "(define-fun f ((x Bool)) Bool (let ((y x) (z missing)) y))",
            DefinitionErrorKind::UnknownSymbol(String::from("missing")),
        ),
        (
            "(define-fun f ((x Bool) (x Bool)) Bool x)",
            DefinitionErrorKind::DuplicateParameter(String::from("x")),
        ),
        (
            "(define-fun f ((x Missing)) Bool true)",
            DefinitionErrorKind::UnknownSort(String::from("Missing")),
        ),
        (
            "(define-fun f ((x Bool)) Bool (f x))",
            DefinitionErrorKind::RecursiveDefinition(String::from("f")),
        ),
        (
            "(define-fun f () Bool c)",
            DefinitionErrorKind::SortMismatch {
                expected: boolean,
                actual: sort,
            },
        ),
        (
            "(define-fun f ((x Bool)) Bool (not c))",
            DefinitionErrorKind::SortMismatch {
                expected: boolean,
                actual: sort,
            },
        ),
        (
            "(define-fun f ((x Bool)) Bool (|not| x x))",
            DefinitionErrorKind::Arity {
                expected: Arity::Exact(1),
                actual: 2,
            },
        ),
        (
            "(define-fun f ((x Bool)) Bool (|true| x))",
            DefinitionErrorKind::Arity {
                expected: Arity::Exact(0),
                actual: 1,
            },
        ),
        (
            "(define-fun f ((x Bool)) Bool (forall ((y Bool)) y))",
            DefinitionErrorKind::UnsupportedTerm(String::from("forall")),
        ),
        (
            "(define-fun f ((x Bool)) Bool (g x) extra)",
            DefinitionErrorKind::MalformedCommand,
        ),
        (
            "(define-fun f ((x Bool)) Bool (x true))",
            DefinitionErrorKind::BoundSymbolApplication(String::from("x")),
        ),
        (
            "(define-fun-rec f ((x Bool)) Bool x)",
            DefinitionErrorKind::UnsupportedCommand(String::from("define-fun-rec")),
        ),
        (
            "(define-funs-rec ((f ((x Bool)) Bool)) (x))",
            DefinitionErrorKind::UnsupportedCommand(String::from("define-funs-rec")),
        ),
        (
            "(define-const f Bool true)",
            DefinitionErrorKind::UnsupportedCommand(String::from("define-const")),
        ),
    ];
    for (source, expected) in cases {
        let before = session.stats();
        let generation = session.query_generation();
        let error = define_fun(&mut session, form(source)).unwrap_err();
        assert_eq!(error.kind, expected, "{source}");
        assert_eq!(error.span.source.as_ref(), "definitions.smt2");
        assert!(error.span.end > error.span.start, "{source}");
        assert_eq!(session.stats(), before, "{source}");
        assert_eq!(session.query_generation(), generation, "{source}");
        assert_eq!(
            session.lookup_definition("f"),
            Err(SessionError::UnknownDefinition)
        );
    }
    define_fun(&mut session, form("(define-fun f ((x Bool)) Bool (g x))")).unwrap();
    let before = session.stats();
    let generation = session.query_generation();
    let duplicate = define_fun(&mut session, form("(define-fun f () Bool true)")).unwrap_err();
    assert_eq!(
        duplicate.kind,
        DefinitionErrorKind::Session(SessionError::DuplicateDeclaration(String::from("f")))
    );
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    let duplicate_declaration =
        define_fun(&mut session, form("(define-fun g () Bool true)")).unwrap_err();
    assert_eq!(
        duplicate_declaration.kind,
        DefinitionErrorKind::Session(SessionError::DuplicateDeclaration(String::from("g")))
    );
}

#[test]
fn definitions_have_scoped_nonreused_identity_and_owned_records() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let first = define_fun(&mut session, form("(define-fun c () Bool true)")).unwrap();
    let owned = session.definition(first).unwrap();
    let generation = session.query_generation();
    assert_eq!(session.lookup_definition("c"), Ok(first));
    session.pop(1).unwrap();
    assert_eq!(
        session.definition(first).err(),
        Some(SessionError::RetiredDefinition)
    );
    assert_eq!(
        session.lookup_definition("c"),
        Err(SessionError::UnknownDefinition)
    );
    let second = define_fun(&mut session, form("(define-fun c () Bool false)")).unwrap();
    assert_ne!(first, second);
    assert!(session.query_generation() > generation);
    session.reset_assertions().unwrap();
    assert_eq!(
        session.definition(second).err(),
        Some(SessionError::RetiredDefinition)
    );
    let third = define_fun(&mut session, form("(define-fun c () Bool true)")).unwrap();
    assert_ne!(third, second);
    session.reset().unwrap();
    assert_eq!(
        session.definition(third).err(),
        Some(SessionError::RetiredDefinition)
    );
    let fourth = define_fun(&mut session, form("(define-fun c () Bool true)")).unwrap();
    assert_ne!(fourth, third);
    assert_eq!(owned.name, "c");
    assert_eq!(
        owned.template.nodes[owned.template.root].operator,
        TemplateOperator::Core(Operator::BoolConst(true))
    );
    assert_eq!(owned.original.span.source.as_ref(), "definitions.smt2");
    assert_eq!(session.stats().storage.live_terms, 0);
}

#[test]
fn deep_definition_and_owned_template_survive_reader_advance() {
    let mut session = Session::new();
    let depth = 4096;
    let source = format!(
        "(define-fun deep () Bool {}true{}) (define-fun c () Bool false)",
        "(not ".repeat(depth),
        ")".repeat(depth)
    );
    let mut reader = SExprReader::new("stream.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let first = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected deep form, got {other:?}"),
    };
    let deep = define_fun(&mut session, first).unwrap();
    assert_eq!(
        session.definition(deep).unwrap().template.nodes.len(),
        depth + 1
    );
    let second = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected next form, got {other:?}"),
    };
    let id = define_fun(&mut session, second).unwrap();
    assert_eq!(
        session
            .definition(id)
            .unwrap()
            .original
            .span
            .source
            .as_ref(),
        "stream.smt2"
    );
    assert_eq!(session.lookup_definition("c"), Ok(id));
}

#[test]
fn popping_interleaved_names_keeps_outer_symbols_resolvable() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let declare_all = |session: &mut Session, prefix: &str| {
        let mut declarations = Vec::new();
        let mut definitions = Vec::new();
        for index in 0..40 {
            let name = format!("{prefix}{index}");
            if index % 3 == 0 {
                let source = format!("(define-fun {name} () Bool true)");
                definitions.push((name, define_fun(session, form(&source)).unwrap()));
            } else {
                let declaration = session.declare(name.as_str(), &[], boolean).unwrap();
                declarations.push((name, declaration));
            }
        }
        (declarations, definitions)
    };
    let (declarations, definitions) = declare_all(&mut session, "outer");
    session.push(1).unwrap();
    declare_all(&mut session, "inner");
    session.pop(1).unwrap();
    for (name, declaration) in declarations {
        assert_eq!(session.lookup_declaration(&name), Ok(declaration));
    }
    for (name, definition) in definitions {
        assert_eq!(session.lookup_definition(&name), Ok(definition));
    }
    for index in 0..40 {
        let name = format!("inner{index}");
        assert_eq!(
            session.lookup_definition(&name),
            Err(SessionError::UnknownDefinition)
        );
        session.declare(name, &[], boolean).unwrap();
    }
}
