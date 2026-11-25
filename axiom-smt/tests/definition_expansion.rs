use axiom_smt::definition::define_fun;
use axiom_smt::elaboration::{elaborate, ElaborateErrorKind, ElaboratedTerm};
use axiom_smt::query::CheckLimits;
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{QueryAssumption, Session, SessionError};
use axiom_smt::term::{Arity, Operator};

fn form(source: &str) -> SExpr {
    let mut reader = SExprReader::new("expansion.smt2");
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

#[test]
fn defined_function_is_body_equivalent_and_keeps_owned_substitution_ancestry() {
    let mut session = Session::new();
    let id = define_fun(&mut session, form("(define-fun f ((x Bool)) Bool (not x))")).unwrap();
    let result = lower(&mut session, "(f true)");
    let direct = lower(&mut session, "(not true)");
    assert_eq!(result.term, direct.term);
    assert_eq!(session.term(result.term).unwrap().operator, Operator::Not);
    assert_eq!(session.stats().active_declarations, 0);
    assert_eq!(result.expansions.len(), 1);
    let expansion = &result.expansions[0];
    assert_eq!(expansion.definition.id, id);
    assert_eq!(expansion.parent, None);
    assert_eq!(expansion.arguments.len(), 1);
    assert_eq!(expansion.result, result.term);
    assert_eq!(
        (expansion.call_source.start, expansion.call_source.end),
        (0, 8)
    );
    assert_eq!(
        (
            expansion.argument_sources[0].start,
            expansion.argument_sources[0].end
        ),
        (3, 7)
    );
    assert_eq!(expansion.substitutions.len(), 1);
    let substitution = &expansion.substitutions[0];
    assert_eq!(substitution.parameter, 0);
    assert_eq!(substitution.actual_source, expansion.argument_sources[0]);
    assert_eq!(
        substitution.formal_source,
        expansion.definition.parameters[0].source
    );
    assert_eq!(substitution.term, expansion.arguments[0]);
    assert_eq!(
        expansion.node_terms[expansion.definition.template.root],
        result.term
    );
}

#[test]
fn nested_definitions_let_uf_ite_and_quoted_core_match_direct_terms() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("a", &[], sort).unwrap();
    session.declare("g", &[sort], sort).unwrap();
    let identity = define_fun(
        &mut session,
        form("(define-fun identity ((x S)) S (let ((copy x)) copy))"),
    )
    .unwrap();
    let predicate = define_fun(
        &mut session,
        form("(define-fun predicate ((x S) (flag Bool)) Bool (|and| flag (= (g (identity x)) a)))"),
    )
    .unwrap();
    let pick = define_fun(
        &mut session,
        form("(define-fun pick ((x S) (flag Bool)) S (ite (predicate x flag) (identity x) a))"),
    )
    .unwrap();
    let result = lower(&mut session, "(pick a |true|)");
    let direct = lower(&mut session, "(ite (and true (= (g a) a)) a a)");
    assert_eq!(result.term, direct.term);
    assert_eq!(session.term_sort(result.term), Ok(sort));
    let root = result
        .expansions
        .iter()
        .find(|e| e.definition.id == pick)
        .unwrap();
    assert_eq!(root.result, result.term);
    assert!(result
        .expansions
        .iter()
        .any(|e| e.definition.id == predicate && e.parent == Some(root.id)));
    assert!(result
        .expansions
        .iter()
        .any(|e| e.definition.id == identity && e.parent.is_some()));
    assert!(result
        .expansions
        .iter()
        .any(|e| e.definition.id == identity && !e.definition.template.bindings.is_empty()));
    assert_eq!(root.argument_sources[1].source.as_ref(), "expansion.smt2");
    assert_eq!(session.stats().active_declarations, 2);

    let quoted = lower(&mut session, "(|and| (|not| |false|) |true|)");
    let plain = lower(&mut session, "(and (not false) true)");
    assert_eq!(quoted.term, plain.term);
    assert!(quoted.expansions.is_empty());
}

#[test]
fn repeated_formal_uses_share_argument_and_keep_distinct_source_occurrences() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("a", &[], sort).unwrap();
    define_fun(&mut session, form("(define-fun same ((x S)) Bool (= x x))")).unwrap();
    let result = lower(&mut session, "(same a)");
    let direct = lower(&mut session, "(= a a)");
    assert_eq!(result.term, direct.term);
    let expansion = &result.expansions[0];
    assert_eq!(expansion.substitutions.len(), 2);
    assert_ne!(
        expansion.substitutions[0].use_source,
        expansion.substitutions[1].use_source
    );
    assert_eq!(
        expansion.substitutions[0].term,
        expansion.substitutions[1].term
    );
    assert_eq!(expansion.substitutions[0].term, expansion.arguments[0]);
}

#[test]
fn wrong_calls_and_late_failure_rollback_then_reader_continues() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("a", &[], sort).unwrap();
    define_fun(&mut session, form("(define-fun f ((x Bool)) Bool (not x))")).unwrap();
    let before = session.stats();
    let generation = session.query_generation();
    let arity = elaborate(&mut session, form("(f true false)")).unwrap_err();
    assert_eq!(
        arity.kind,
        ElaborateErrorKind::Arity {
            expected: Arity::Exact(1),
            actual: 2
        }
    );
    let sort_error = elaborate(&mut session, form("(f a)")).unwrap_err();
    assert_eq!(
        sort_error.kind,
        ElaborateErrorKind::SortMismatch {
            expected: session.bool_sort(),
            actual: sort
        }
    );
    assert_eq!((sort_error.span.start, sort_error.span.end), (3, 4));

    let mut reader = SExprReader::new("stream.smt2");
    reader.feed(b"(and (f true) missing) (f false)").unwrap();
    reader.finish();
    let first = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected first form, got {other:?}"),
    };
    let late = elaborate(&mut session, first).unwrap_err();
    assert_eq!(
        late.kind,
        ElaborateErrorKind::UnknownSymbol(String::from("missing"))
    );
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    let second = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected second form, got {other:?}"),
    };
    let good = elaborate(&mut session, second).unwrap();
    assert_eq!(session.term(good.term).unwrap().operator, Operator::Not);
    assert_eq!(
        good.expansions[0].call_source.source.as_ref(),
        "stream.smt2"
    );
}

#[test]
fn scope_redefinition_preserves_old_expansion_and_snapshot() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let first = define_fun(&mut session, form("(define-fun f () Bool true)")).unwrap();
    let old = lower(&mut session, "f");
    assert_eq!(
        session.term(old.term).unwrap().operator,
        Operator::BoolConst(true)
    );
    session.assert(old.term, None).unwrap();
    let snapshot = session.prepare_query(&[], Default::default()).unwrap();
    session.pop(1).unwrap();
    assert_eq!(
        session.definition(first).err(),
        Some(SessionError::RetiredDefinition)
    );
    assert_eq!(
        Session::new().definition(first).err(),
        Some(SessionError::UnknownDefinition)
    );
    let second = define_fun(&mut session, form("(define-fun f () Bool false)")).unwrap();
    let new = lower(&mut session, "|f|");
    assert_ne!(first, second);
    assert_ne!(old.term, new.term);
    assert_eq!(old.expansions[0].definition.id, first);
    assert_eq!(new.expansions[0].definition.id, second);
    session.reset().unwrap();
    assert_eq!(old.expansions[0].definition.name, "f");
    assert_eq!(old.expansions[0].result, old.term);
    assert!(snapshot.term(old.term).is_some());
}

#[test]
fn long_definition_chains_stop_at_expansion_depth_limit_without_mutation() {
    let mut session = Session::new();
    define_fun(&mut session, form("(define-fun d0 () Bool true)")).unwrap();
    for index in 1..260 {
        let source = format!("(define-fun d{index} () Bool (and true d{}))", index - 1);
        define_fun(&mut session, form(&source)).unwrap();
    }
    let before = session.stats();
    let generation = session.query_generation();
    let error = elaborate(&mut session, form("d259")).unwrap_err();
    assert_eq!(
        error.kind,
        ElaborateErrorKind::ExpansionDepthExceeded { limit: 256 }
    );
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    let shallow = lower(&mut session, "d32");
    assert_eq!(session.term(shallow.term).unwrap().operator, Operator::And);
    assert_eq!(shallow.expansions.len(), 33);
    assert_eq!(lower(&mut session, "d1").expansions.len(), 2);
}

#[test]
fn textual_assertion_keeps_source_and_side_support_after_producer_retirement() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let boolean = session.bool_sort();
    let p = session.declare("p", &[], boolean).unwrap();
    let q = session.declare("q", &[], boolean).unwrap();
    let definition = define_fun(
        &mut session,
        form("(define-fun f ((x Bool)) Bool (and x p))"),
    )
    .unwrap();
    let source = lower(
        &mut session,
        "(let ((used (f q)) (unused (not p))) (or used p))",
    );
    let side_term = source.bindings[1].value;
    let id = session
        .assert_elaborated(source.clone(), Some("named".into()))
        .unwrap();
    let native = session.bool_const(true).unwrap();
    let native_id = session.assert(native, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.pop(1).unwrap();
    session.reset().unwrap();
    drop(session);

    let retained = snapshot.assertion_source(id).unwrap();
    assert_eq!(retained.original, source.original);
    assert_eq!(retained.bindings, source.bindings);
    assert_eq!(retained.substitutions, source.substitutions);
    assert_eq!(retained.expansions, source.expansions);
    assert_eq!(retained.expansions[0].definition.id, definition);
    assert_eq!(snapshot.assertions()[0].id, id);
    assert_eq!(
        snapshot.assertions()[0].original_name.as_deref(),
        Some("named")
    );
    assert!(snapshot.assertion_source(native_id).is_none());
    assert!(snapshot.term(side_term).is_some());
    assert!(snapshot.declaration(p).is_some());
    assert!(snapshot.declaration(q).is_some());
    assert_eq!(
        snapshot.source_definition(definition).unwrap().original,
        form("(define-fun f ((x Bool)) Bool (and x p))")
    );
}

#[test]
fn textual_assumption_ordinals_keep_defined_compound_and_constant_sources() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let p_decl = session.declare("p", &[], boolean).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let compound =
        define_fun(&mut session, form("(define-fun d () Bool (and p (not p)))")).unwrap();
    let constant = define_fun(&mut session, form("(define-fun c () Bool true)")).unwrap();
    let first = lower(&mut session, "d");
    let opposite = lower(&mut session, "(not d)");
    let repeat = lower(&mut session, "d");
    let truth = lower(&mut session, "(not c)");
    let snapshot = session
        .prepare_query_inputs(
            &[
                QueryAssumption::Textual(&first),
                QueryAssumption::Native(p),
                QueryAssumption::Textual(&opposite),
                QueryAssumption::Textual(&repeat),
                QueryAssumption::Textual(&truth),
            ],
            CheckLimits::default(),
        )
        .unwrap();
    assert_eq!(snapshot.assumptions().len(), 5);
    assert_eq!(snapshot.assumptions()[0].atom, first.term);
    assert_eq!(
        snapshot.assumptions()[0].term,
        snapshot.assumptions()[3].term
    );
    assert_eq!(snapshot.assumptions()[2].atom, first.term);
    assert!(snapshot.assumptions()[2].negated);
    assert!(!snapshot.assumptions()[3].negated);
    assert!(snapshot.assumption_source(1).is_none());
    for (ordinal, source) in [(0, &first), (2, &opposite), (3, &repeat), (4, &truth)] {
        assert_eq!(
            snapshot.assumption_source(ordinal).unwrap().original,
            source.original
        );
    }
    assert_eq!(snapshot.source_definition(compound).unwrap().name, "d");
    assert_eq!(snapshot.source_definition(constant).unwrap().name, "c");
    session.reset().unwrap();
    drop(session);
    assert!(snapshot.term(first.term).is_some());
    assert!(snapshot.term(truth.term).is_some());
}

#[test]
fn altered_records_and_late_assumption_failure_are_atomic() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    session.declare("p", &[], boolean).unwrap();
    define_fun(&mut session, form("(define-fun f ((x Bool)) Bool (not x))")).unwrap();
    let good = lower(&mut session, "(let ((x (f p))) (and x p))");
    let baseline = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let fresh = lower(&mut session, "(let ((x (f p))) (and x p))");
    let mut variants = Vec::new();
    let mut changed = fresh.clone();
    changed.original = form("p");
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.term = lower(&mut session, "p").term;
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.steps[0].term = lower(&mut session, "true").term;
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.declarations[0].source = form("other").span;
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.bindings[0].value = lower(&mut session, "p").term;
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.substitutions[0].source = form("other").span;
    variants.push(changed);
    let mut changed = fresh.clone();
    changed.expansions[0].result = lower(&mut session, "p").term;
    variants.push(changed);
    let mut changed = fresh.clone();
    std::sync::Arc::make_mut(&mut changed.expansions[0].definition).name = "altered".into();
    variants.push(changed);

    let before = session.stats();
    let generation = session.query_generation();
    for (index, changed) in variants.into_iter().enumerate() {
        assert_eq!(
            session.assert_elaborated(changed.clone(), None),
            Err(SessionError::InvalidElaboratedTerm),
            "variant {index}"
        );
        assert_eq!(
            session
                .prepare_query_inputs(
                    &[QueryAssumption::Textual(&changed)],
                    CheckLimits::default()
                )
                .err(),
            Some(SessionError::InvalidElaboratedTerm)
        );
        assert_eq!(session.stats(), before);
        assert_eq!(session.query_generation(), generation);
        assert!(session.ensure_current_query(&baseline).is_ok());
    }

    let allowed = lower(&mut session, "p");
    let unsupported = lower(&mut session, "(and p p)");
    let before = session.stats();
    let generation = session.query_generation();
    assert_eq!(
        session
            .prepare_query_inputs(
                &[
                    QueryAssumption::Textual(&allowed),
                    QueryAssumption::Textual(&unsupported)
                ],
                CheckLimits::default()
            )
            .err(),
        Some(SessionError::InvalidTextualAssumption)
    );
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    assert_eq!(
        session.assert_elaborated(good, None),
        Err(SessionError::InvalidElaboratedTerm)
    );
    assert!(session
        .prepare_query_inputs(
            &[QueryAssumption::Textual(&allowed)],
            CheckLimits::default()
        )
        .is_ok());
    assert_eq!(
        session.assert_elaborated(fresh, None),
        Err(SessionError::InvalidElaboratedTerm)
    );
    let valid = lower(&mut session, "(let ((x (f p))) (and x p))");
    assert!(session.assert_elaborated(valid, None).is_ok());
}

#[test]
fn textual_source_requires_current_owner_generation_and_nullary_boolean_symbol() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("a", &[], sort).unwrap();
    session.declare("p", &[], session.bool_sort()).unwrap();
    define_fun(&mut session, form("(define-fun nonbool () S a)")).unwrap();
    define_fun(
        &mut session,
        form("(define-fun parameterized ((x Bool)) Bool x)"),
    )
    .unwrap();
    let nonbool = lower(&mut session, "nonbool");
    let parameterized = lower(&mut session, "(parameterized p)");
    let before = session.stats();
    let generation = session.query_generation();
    assert_eq!(
        session
            .prepare_query_inputs(
                &[QueryAssumption::Textual(&nonbool)],
                CheckLimits::default()
            )
            .err(),
        Some(SessionError::InvalidTextualAssumption)
    );
    assert_eq!(
        session
            .prepare_query_inputs(
                &[QueryAssumption::Textual(&parameterized)],
                CheckLimits::default()
            )
            .err(),
        Some(SessionError::InvalidTextualAssumption)
    );
    assert_eq!(
        session.assert_elaborated(nonbool, None),
        Err(SessionError::NonBooleanAssertion { actual: sort })
    );
    assert_eq!(session.stats(), before);
    assert_eq!(session.query_generation(), generation);
    let local = lower(&mut session, "p");
    let mut foreign = Session::new();
    assert_eq!(
        foreign.assert_elaborated(local.clone(), None),
        Err(SessionError::InvalidElaboratedTerm)
    );
    assert_eq!(
        foreign
            .prepare_query_inputs(&[QueryAssumption::Textual(&local)], CheckLimits::default())
            .err(),
        Some(SessionError::InvalidElaboratedTerm)
    );
    session.push(1).unwrap();
    let id = define_fun(&mut session, form("(define-fun retired () Bool p)")).unwrap();
    let retired = lower(&mut session, "retired");
    session.pop(1).unwrap();
    assert_eq!(
        session.definition(id).err(),
        Some(SessionError::RetiredDefinition)
    );
    assert_eq!(
        session
            .prepare_query_inputs(
                &[QueryAssumption::Textual(&retired)],
                CheckLimits::default()
            )
            .err(),
        Some(SessionError::InvalidElaboratedTerm)
    );
    assert!(elaborate(&mut session, form("retired")).is_err());
}
