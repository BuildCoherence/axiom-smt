use axiom_smt::session::{Session, SessionError};
use axiom_smt::term::{Operator, TermError};

#[test]
fn nested_scopes_preserve_outer_state_and_retire_inner_symbols() {
    let mut session = Session::new();
    let root_sort = session.declare_sort("S").unwrap();
    let root = session.declare("root", &[], root_sort).unwrap();
    let root_term = session.apply(root, &[]).unwrap();
    let root_truth = session.bool_const(true).unwrap();
    let root_assertion = session.assert(root_truth, Some("origin".into())).unwrap();
    session.push(0).unwrap();
    session.pop(0).unwrap();
    assert_eq!(session.stats().scopes, 1);

    session.push(1).unwrap();
    let inner_sort = session.declare_sort("Inner").unwrap();
    let inner = session.declare("inner", &[root_sort], inner_sort).unwrap();
    let inner_term = session.apply(inner, &[root_term]).unwrap();
    let equal = session
        .construct(Operator::Equal, &[inner_term, inner_term])
        .unwrap();
    session.push(1).unwrap();
    let inner_assertion = session.assert(equal, None).unwrap();
    assert_eq!(
        session.assertions().map(|a| a.id).collect::<Vec<_>>(),
        vec![root_assertion, inner_assertion]
    );
    assert_eq!(session.term_sort(inner_term).unwrap(), inner_sort);
    assert_eq!(session.lookup_sort("Inner").unwrap(), inner_sort);
    assert_eq!(session.lookup_declaration("inner").unwrap(), inner);

    session.pop(1).unwrap();
    assert_eq!(session.lookup_declaration("inner").unwrap(), inner);
    session.pop(1).unwrap();
    assert_eq!(session.stats().scopes, 1);
    assert_eq!(session.lookup_sort("S").unwrap(), root_sort);
    assert_eq!(session.lookup_declaration("root").unwrap(), root);
    assert_eq!(session.term_sort(root_term).unwrap(), root_sort);
    assert_eq!(
        session.assertions().map(|a| a.id).collect::<Vec<_>>(),
        vec![root_assertion]
    );
    assert_eq!(
        session
            .assertion(root_assertion)
            .unwrap()
            .original_name
            .as_deref(),
        Some("origin")
    );
    assert!(session.assertion(inner_assertion).is_none());
    assert_eq!(
        session.lookup_sort("Inner"),
        Err(SessionError::UnknownSort("Inner".into()))
    );
    assert_eq!(
        session.lookup_declaration("inner"),
        Err(SessionError::UnknownDeclaration("inner".into()))
    );
    assert_eq!(
        session.sort_name(inner_sort),
        Err(SessionError::RetiredSort)
    );
    assert!(matches!(
        session.declaration(inner),
        Err(SessionError::RetiredDeclaration)
    ));
    assert_eq!(session.assert(equal, None), Err(SessionError::RetiredSort));
    assert_eq!(session.stats().active_declarations, 1);
    assert_eq!(session.stats().retired_declarations, 1);
    assert_eq!(session.stats().active_assertions, 1);
    assert_eq!(session.stats().retired_assertions, 1);
    assert_eq!(session.stats().storage.live_declarations, 2);
    assert_eq!(session.stats().storage.retired_declarations, 0);
    assert!(session.stats().storage.live_terms >= 3);
    assert_eq!(session.stats().storage.retired_terms, 0);
    assert!(session.stats().retired_terms >= 2);
    assert_eq!(
        session.stats().visible_terms + session.stats().retired_terms,
        session.stats().storage.live_terms
    );

    session.push(1).unwrap();
    let redeclared_sort = session.declare_sort("Inner").unwrap();
    let redeclared = session
        .declare("inner", &[root_sort], redeclared_sort)
        .unwrap();
    assert_ne!(inner_sort, redeclared_sort);
    assert_ne!(inner, redeclared);
    assert_eq!(
        session.apply(inner, &[root_term]),
        Err(SessionError::RetiredDeclaration)
    );
    let replacement = session.apply(redeclared, &[root_term]).unwrap();
    assert_ne!(replacement, inner_term);
    assert_eq!(
        session.construct(Operator::Equal, &[replacement, inner_term]),
        Err(SessionError::RetiredSort)
    );
}

#[test]
fn failed_commands_leave_names_scopes_assertions_and_storage_unchanged() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let sort = session.declare_sort("S").unwrap();
    let constant = session.declare("c", &[], sort).unwrap();
    let term = session.apply(constant, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let initial = session.assert(truth, None).unwrap();
    let baseline = session.stats();

    assert_eq!(
        session.pop(1),
        Err(SessionError::ScopeUnderflow {
            requested: 1,
            available: 0
        })
    );
    assert_eq!(session.push(usize::MAX), Err(SessionError::ScopeOverflow));
    assert_eq!(
        session.declare_sort("S"),
        Err(SessionError::DuplicateSort("S".into()))
    );
    assert_eq!(
        session.declare_sort("Bool"),
        Err(SessionError::DuplicateSort("Bool".into()))
    );
    assert_eq!(
        session.declare("c", &[], bool_sort),
        Err(SessionError::DuplicateDeclaration("c".into()))
    );
    assert_eq!(
        session.assert(term, None),
        Err(SessionError::NonBooleanAssertion { actual: sort })
    );
    assert_eq!(
        session.set_global_declarations(true),
        Err(SessionError::UnsupportedGlobalDeclarations)
    );
    assert_eq!(session.stats(), baseline);
    assert_eq!(session.lookup_sort("S").unwrap(), sort);
    assert_eq!(session.lookup_declaration("c").unwrap(), constant);
    assert_eq!(
        session.assertions().map(|a| a.id).collect::<Vec<_>>(),
        vec![initial]
    );

    let mut other = Session::new();
    let foreign_sort = other.declare_sort("S").unwrap();
    let foreign_decl = other.declare("p", &[], other.bool_sort()).unwrap();
    let foreign_term = other.apply(foreign_decl, &[]).unwrap();
    assert_eq!(
        session.declare("bad", &[foreign_sort], bool_sort),
        Err(SessionError::Term(TermError::ForeignContext))
    );
    assert_eq!(
        session.apply(foreign_decl, &[]),
        Err(SessionError::Term(TermError::ForeignContext))
    );
    assert_eq!(
        session.assert(foreign_term, None),
        Err(SessionError::Term(TermError::ForeignContext))
    );
    assert_eq!(
        session.assertion(other.assert(foreign_term, None).unwrap()),
        None
    );
    assert_eq!(session.stats(), baseline);
}

#[test]
fn nested_retired_symbol_is_rejected_even_when_top_level_sort_is_boolean() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let p_term = session.apply(p, &[]).unwrap();
    let negated = session.construct(Operator::Not, &[p_term]).unwrap();
    session.pop(1).unwrap();
    let baseline = session.stats();
    assert_eq!(
        session.assert(negated, None),
        Err(SessionError::RetiredDeclaration)
    );
    assert_eq!(
        session.construct(Operator::Not, &[negated]),
        Err(SessionError::RetiredDeclaration)
    );
    assert_eq!(session.stats(), baseline);
}

#[test]
fn repeated_formula_keeps_distinct_assertion_ids_and_original_names() {
    let mut session = Session::new();
    let truth = session.bool_const(true).unwrap();
    let first = session.assert(truth, Some("first".into())).unwrap();
    session.push(1).unwrap();
    let second = session.assert(truth, Some("second".into())).unwrap();
    assert_ne!(first, second);
    assert_eq!(
        session.assertions().map(|a| a.term).collect::<Vec<_>>(),
        vec![truth, truth]
    );
    assert_eq!(
        session.assertion(second).unwrap().original_name.as_deref(),
        Some("second")
    );
    session.pop(1).unwrap();
    assert!(session.assertion(second).is_none());
    let third = session.assert(truth, None).unwrap();
    assert_ne!(second, third);
    assert_eq!(
        session.assertions().map(|a| a.id).collect::<Vec<_>>(),
        vec![first, third]
    );
    assert_eq!(session.stats().storage.live_terms, 1);
    assert_eq!(session.stats().visible_terms, 1);
    assert_eq!(session.stats().retired_terms, 0);
}

#[test]
fn sort_and_function_namespaces_are_independent() {
    let mut session = Session::new();
    let s = session.declare_sort("item").unwrap();
    let f = session.declare("item", &[], s).unwrap();
    assert_eq!(session.lookup_sort("item").unwrap(), s);
    assert_eq!(session.lookup_declaration("item").unwrap(), f);
    session.push(1).unwrap();
    assert_eq!(
        session.declare_sort("item"),
        Err(SessionError::DuplicateSort("item".into()))
    );
    assert_eq!(
        session.declare("item", &[], s),
        Err(SessionError::DuplicateDeclaration("item".into()))
    );
    session.pop(1).unwrap();
    assert_eq!(session.lookup_sort("item").unwrap(), s);
    assert_eq!(session.lookup_declaration("item").unwrap(), f);
}
