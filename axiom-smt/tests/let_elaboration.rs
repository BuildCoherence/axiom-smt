use axiom_smt::elaboration::{elaborate, ElaborateErrorKind, ElaboratedTerm, UnsupportedTerm};
use axiom_smt::query::CheckLimits;
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::Session;
use axiom_smt::term::{Operator, Term};

fn form(source: &str) -> SExpr {
    let mut reader = SExprReader::new("let.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected form, got {other:?}"),
    }
}

fn lower(session: &mut Session, source: &str) -> ElaboratedTerm {
    elaborate(session, form(source)).unwrap()
}

fn boolean(session: &Session, term: Term, outer: Term, outer_value: bool) -> bool {
    if term == outer {
        return outer_value;
    }
    let view = session.term(term).unwrap();
    let arguments: Vec<Term> = view.arguments().collect();
    match view.operator {
        Operator::BoolConst(value) => value,
        Operator::Not => !boolean(session, arguments[0], outer, outer_value),
        Operator::And => arguments
            .into_iter()
            .all(|term| boolean(session, term, outer, outer_value)),
        Operator::Or => arguments
            .into_iter()
            .any(|term| boolean(session, term, outer, outer_value)),
        Operator::Equal => {
            boolean(session, arguments[0], outer, outer_value)
                == boolean(session, arguments[1], outer, outer_value)
        }
        other => panic!("unexpected Boolean operator {other:?}"),
    }
}

#[test]
fn simultaneous_rhs_uses_outer_name_and_body_shadows_it() {
    let mut session = Session::new();
    let outer_declaration = session.declare("x", &[], session.bool_sort()).unwrap();
    let outer = lower(&mut session, "x").term;
    let source = "(let ((x false) (y x)) (and (not x) y))";
    let result = lower(&mut session, source);
    assert_eq!(result.bindings.len(), 2);
    assert_eq!(result.bindings[0].name, "x");
    assert_eq!(
        session.term(result.bindings[0].value).unwrap().operator,
        Operator::BoolConst(false)
    );
    assert_eq!(result.bindings[1].name, "y");
    assert_eq!(result.bindings[1].value, outer);
    assert_eq!(result.substitutions.len(), 2);
    assert_eq!(result.substitutions[0].binding, result.bindings[0].id);
    assert_eq!(result.substitutions[1].binding, result.bindings[1].id);
    assert_eq!(
        result.declarations.last().unwrap().declaration,
        outer_declaration
    );
    assert_eq!(
        &source[result.bindings[0].name_source.start..result.bindings[0].name_source.end],
        "x"
    );
    assert_eq!(
        (
            result.bindings[0].scope_source.start,
            result.bindings[0].scope_source.end
        ),
        (0, source.len())
    );
    assert_eq!(session.lookup_declaration("x"), Ok(outer_declaration));
    assert!(session.lookup_declaration("y").is_err());
    for outer_value in [false, true] {
        assert_eq!(
            boolean(&session, result.term, outer, outer_value),
            outer_value
        );
    }
    assert_eq!(result.steps.last().unwrap().term, result.term);
    assert_eq!(result.steps.last().unwrap().source.end, source.len());
}

#[test]
fn sibling_bindings_never_resolve_each_other_without_outer_name() {
    let mut session = Session::new();
    let before = session.stats();
    let generation = session.query_generation();
    let source = "(let ((x false) (y x)) y)";
    let error = elaborate(&mut session, form(source)).unwrap_err();
    assert_eq!(error.kind, ElaborateErrorKind::UnknownSymbol("x".into()));
    assert_eq!(&source[error.span.start..error.span.end], "x");
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    let later = lower(&mut session, "(let ((x false)) x)");
    assert_eq!(
        session.term(later.term).unwrap().operator,
        Operator::BoolConst(false)
    );
}

#[test]
fn nested_shadowing_and_quoted_names_preserve_binder_ancestry() {
    let mut session = Session::new();
    let source = "(let ((|let| true) (x false)) (and |let| (let ((x true) (y x)) (or x y))))";
    let result = lower(&mut session, source);
    assert_eq!(result.bindings.len(), 4);
    assert_eq!(result.bindings[0].name, "let");
    assert_eq!(result.bindings[1].name, "x");
    assert_eq!(result.bindings[2].name, "x");
    assert_eq!(result.bindings[3].name, "y");
    assert_ne!(result.bindings[1].id, result.bindings[2].id);
    assert_eq!(result.bindings[3].value, result.bindings[1].value);
    assert_eq!(result.substitutions[0].binding, result.bindings[0].id);
    assert_eq!(result.substitutions[1].binding, result.bindings[1].id);
    assert_eq!(result.substitutions[2].binding, result.bindings[2].id);
    assert_eq!(result.substitutions[3].binding, result.bindings[3].id);
    let false_term = session.bool_const(false).unwrap();
    assert!(boolean(&session, result.term, false_term, false));
    for substitution in &result.substitutions {
        let binding = &result.bindings[substitution.binding.0];
        assert_eq!(substitution.term, binding.value);
        assert_eq!(substitution.source.source.as_ref(), "let.smt2");
    }
    assert!(session.lookup_declaration("let").is_err());
    assert!(session.lookup_declaration("x").is_err());
}

#[test]
fn malformed_duplicate_and_core_symbol_binders_have_precise_errors() {
    let mut session = Session::new();
    for source in [
        "(let () true)",
        "(let x true)",
        "(let (x) true)",
        "(let ((x)) true)",
        "(let (((x) true)) true)",
        "(let ((let true)) true)",
        "(let ((x true)) true false)",
    ] {
        let error = elaborate(&mut session, form(source)).unwrap_err();
        assert_eq!(error.kind, ElaborateErrorKind::MalformedLet, "{source}");
        assert!(error.span.end <= source.len());
    }
    let duplicate = "(let ((x true) (|x| false)) x)";
    let error = elaborate(&mut session, form(duplicate)).unwrap_err();
    assert_eq!(error.kind, ElaborateErrorKind::DuplicateBinder("x".into()));
    assert_eq!(&duplicate[error.span.start..error.span.end], "|x|");

    for name in ["true", "not", "=", "|and|"] {
        let source = format!("(let (({name} false)) {name})");
        let lowered = elaborate(&mut session, form(&source)).unwrap();
        assert_eq!(
            session.term(lowered.term).unwrap().operator,
            Operator::BoolConst(false)
        );
    }
    let bare = elaborate(&mut session, form("let")).unwrap_err();
    assert_eq!(
        bare.kind,
        ElaborateErrorKind::Unsupported(UnsupportedTerm::Let)
    );
}

#[test]
fn bound_variable_cannot_be_applied_as_function() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("x", &[sort], sort).unwrap();
    session.declare("a", &[], sort).unwrap();
    let source = "(let ((x a)) (x a))";
    let before = session.stats();
    let error = elaborate(&mut session, form(source)).unwrap_err();
    assert_eq!(
        error.kind,
        ElaborateErrorKind::BoundSymbolApplication("x".into())
    );
    assert_eq!(&source[error.span.start..error.span.end], "x");
    assert_eq!(session.stats(), before);
}

#[test]
fn non_boolean_let_under_uf_and_ite_keeps_sort_and_source() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    let boolean = session.bool_sort();
    session.declare("flag", &[], boolean).unwrap();
    session.declare("a", &[], sort).unwrap();
    session.declare("b", &[], sort).unwrap();
    let function = session.declare("f", &[sort], sort).unwrap();
    let source = "(let ((u (f a)) (v b)) (ite flag u v))";
    let result = lower(&mut session, source);
    assert_eq!(session.term_sort(result.term), Ok(sort));
    assert_eq!(result.bindings.len(), 2);
    assert_eq!(
        session.term(result.bindings[0].value).unwrap().operator,
        Operator::Apply(function)
    );
    assert_eq!(
        &source[result.bindings[0].value_source.start..result.bindings[0].value_source.end],
        "(f a)"
    );
    let view = session.term(result.term).unwrap();
    assert_eq!(view.operator, Operator::Ite);
    let arguments: Vec<_> = view.arguments().collect();
    assert_eq!(arguments[1], result.bindings[0].value);
    assert_eq!(arguments[2], result.bindings[1].value);
    assert_eq!(result.substitutions.len(), 2);
    let under_uf = lower(&mut session, "(let ((u a)) (f u))");
    let applied = session.term(under_uf.term).unwrap();
    assert_eq!(applied.operator, Operator::Apply(function));
    assert_eq!(applied.arguments().next(), Some(under_uf.bindings[0].value));
    assert_eq!(under_uf.substitutions[0].binding, under_uf.bindings[0].id);
}

#[test]
fn nested_late_failure_rolls_back_then_snapshot_survives_pop_and_reset() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let sort = session.declare_sort("S").unwrap();
    session.declare("a", &[], sort).unwrap();
    session.declare("b", &[], sort).unwrap();
    session.declare("f", &[sort], sort).unwrap();
    let before = session.stats();
    let generation = session.query_generation();
    let failed = "(let ((u (f a)) (v b)) (and (= u v) (let ((z false)) (and z missing))))";
    let error = elaborate(&mut session, form(failed)).unwrap_err();
    assert_eq!(
        error.kind,
        ElaborateErrorKind::UnknownSymbol("missing".into())
    );
    assert_eq!(&failed[error.span.start..error.span.end], "missing");
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);

    let wrong_sort = "(let ((u (f a))) (not u))";
    let error = elaborate(&mut session, form(wrong_sort)).unwrap_err();
    assert!(matches!(error.kind, ElaborateErrorKind::Session(_)));
    assert_eq!(&wrong_sort[error.span.start..error.span.end], "(not u)");
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);

    let result = lower(&mut session, "(let ((u (f a)) (v b)) (= u v))");
    session
        .assert(result.term, Some("original".into()))
        .unwrap();
    let query = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(query.term(result.term).is_some());
    session.pop(1).unwrap();
    session.reset().unwrap();
    assert!(query.term(result.term).is_some());
    assert_eq!(query.term(result.term).unwrap().arguments.len(), 2);
    assert_eq!(result.bindings.len(), 2);
    assert_eq!(result.substitutions.len(), 2);
    assert_eq!(result.bindings[0].name, "u");
    assert_eq!(result.bindings[1].name, "v");
    assert_eq!(result.original.span.source.as_ref(), "let.smt2");
}

#[test]
fn wide_bindings_and_deep_lets_work() {
    let mut session = Session::new();
    let count = 1024;
    let mut wide = String::from("(let (");
    for index in 0..count {
        wide.push_str(&format!("(v{index} true)"));
    }
    wide.push_str(") v1023)");
    let result = lower(&mut session, &wide);
    assert_eq!(result.bindings.len(), count);
    assert_eq!(
        session.term(result.term).unwrap().operator,
        Operator::BoolConst(true)
    );

    let depth = 300;
    let deep = format!(
        "{}x{} true ",
        "(let ((x true)) ".repeat(depth),
        ")".repeat(depth)
    );
    let mut reader = SExprReader::new("deep-let.smt2");
    reader.feed(deep.as_bytes()).unwrap();
    let first = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected deep form, got {other:?}"),
    };
    let deep = elaborate(&mut session, first).unwrap();
    assert_eq!(deep.original.span.source.as_ref(), "deep-let.smt2");
    assert_eq!(deep.bindings.len(), depth);
    let second = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected following form, got {other:?}"),
    };
    let later = elaborate(&mut session, second).unwrap();
    assert_eq!(
        session.term(later.term).unwrap().operator,
        Operator::BoolConst(true)
    );
}
