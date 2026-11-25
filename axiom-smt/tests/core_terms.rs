use axiom_smt::query::CheckLimits;
use axiom_smt::session::{Session, SessionError};
use axiom_smt::term::{Arity, Operator, Sort, Term, TermError};

fn eval_boolean(session: &Session, term: Term) -> bool {
    let view = session.term(term).unwrap();
    let arguments: Vec<bool> = view
        .arguments()
        .map(|argument| eval_boolean(session, argument))
        .collect();
    match view.operator {
        Operator::BoolConst(value) => value,
        Operator::Equal => arguments[0] == arguments[1],
        Operator::Distinct => arguments
            .iter()
            .enumerate()
            .all(|(index, value)| arguments[index + 1..].iter().all(|other| value != other)),
        Operator::Implies => !arguments[0] || arguments[1],
        Operator::Xor => arguments[0] ^ arguments[1],
        Operator::Ite => {
            if arguments[0] {
                arguments[1]
            } else {
                arguments[2]
            }
        }
        other => panic!("unexpected operator: {other:?}"),
    }
}

fn assert_view(session: &Session, term: Term, operator: Operator, sort: Sort, arguments: &[Term]) {
    let view = session.term(term).unwrap();
    assert_eq!(view.operator, operator);
    assert_eq!(view.sort, sort);
    assert_eq!(view.arguments().collect::<Vec<_>>(), arguments);
}

#[test]
fn core_boolean_operators_cover_small_truth_tables() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let literals = [
        session.bool_const(false).unwrap(),
        session.bool_const(true).unwrap(),
    ];

    for left in [false, true] {
        for right in [false, true] {
            let arguments = [literals[left as usize], literals[right as usize]];
            let cases = [
                (Operator::Implies, !left || right),
                (Operator::Xor, left ^ right),
                (Operator::Equal, left == right),
                (Operator::Distinct, left != right),
            ];
            for (operator, expected) in cases {
                let term = session.construct(operator, &arguments).unwrap();
                assert_view(&session, term, operator, boolean, &arguments);
                assert_eq!(eval_boolean(&session, term), expected);
                assert_eq!(session.construct(operator, &arguments).unwrap(), term);
            }
            let reversed = session
                .construct(Operator::Implies, &[arguments[1], arguments[0]])
                .unwrap();
            if left != right {
                assert_ne!(
                    session.construct(Operator::Implies, &arguments).unwrap(),
                    reversed
                );
            }
        }
    }

    for condition in [false, true] {
        for then_value in [false, true] {
            for else_value in [false, true] {
                let arguments = [
                    literals[condition as usize],
                    literals[then_value as usize],
                    literals[else_value as usize],
                ];
                let term = session.construct(Operator::Ite, &arguments).unwrap();
                assert_view(&session, term, Operator::Ite, boolean, &arguments);
                assert_eq!(
                    eval_boolean(&session, term),
                    if condition { then_value } else { else_value }
                );
            }
        }
    }

    for first in [false, true] {
        for second in [false, true] {
            for third in [false, true] {
                let arguments = [
                    literals[first as usize],
                    literals[second as usize],
                    literals[third as usize],
                ];
                let term = session.construct(Operator::Distinct, &arguments).unwrap();
                assert_view(&session, term, Operator::Distinct, boolean, &arguments);
                assert!(!eval_boolean(&session, term));
            }
        }
    }
}

#[test]
fn polymorphic_terms_and_boolean_uf_retain_sorts_and_identity() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let element = session.declare_sort("Element").unwrap();
    let a_declaration = session.declare("a", &[], element).unwrap();
    let b_declaration = session.declare("b", &[], element).unwrap();
    let predicate = session.declare("p", &[boolean, element], boolean).unwrap();
    let other_predicate = session.declare("p2", &[boolean, element], boolean).unwrap();
    let a = session.apply(a_declaration, &[]).unwrap();
    let b = session.apply(b_declaration, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let proposition = session.apply(predicate, &[truth, a]).unwrap();
    let other = session.apply(other_predicate, &[truth, a]).unwrap();
    assert_view(
        &session,
        proposition,
        Operator::Apply(predicate),
        boolean,
        &[truth, a],
    );
    assert_ne!(proposition, other);

    let selected = session
        .construct(Operator::Ite, &[proposition, a, b])
        .unwrap();
    assert_view(
        &session,
        selected,
        Operator::Ite,
        element,
        &[proposition, a, b],
    );
    let distinct = session
        .construct(Operator::Distinct, &[a, b, selected])
        .unwrap();
    assert_view(
        &session,
        distinct,
        Operator::Distinct,
        boolean,
        &[a, b, selected],
    );
    assert_ne!(
        distinct,
        session
            .construct(Operator::Distinct, &[b, a, selected])
            .unwrap()
    );
    let equal = session.construct(Operator::Equal, &[selected, a]).unwrap();
    assert_view(&session, equal, Operator::Equal, boolean, &[selected, a]);
    let xor = session
        .construct(Operator::Xor, &[proposition, other])
        .unwrap();
    assert_view(&session, xor, Operator::Xor, boolean, &[proposition, other]);
    assert_eq!(session.term_sort(xor).unwrap(), boolean);
    assert_eq!(
        session
            .construct(Operator::Ite, &[proposition, a, b])
            .unwrap(),
        selected
    );
}

#[test]
fn invalid_core_terms_leave_storage_and_session_visibility_unchanged() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let element = session.declare_sort("Element").unwrap();
    let declaration = session.declare("a", &[], element).unwrap();
    let a = session.apply(declaration, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let baseline = session.stats();
    let generation = session.query_generation();

    for (operator, expected) in [
        (Operator::Implies, Arity::Exact(2)),
        (Operator::Xor, Arity::Exact(2)),
        (Operator::Distinct, Arity::AtLeast(2)),
        (Operator::Ite, Arity::Exact(3)),
    ] {
        for arguments in [&[][..], &[truth][..]] {
            assert_eq!(
                session.construct(operator, arguments),
                Err(SessionError::Term(TermError::Arity {
                    expected,
                    actual: arguments.len(),
                }))
            );
        }
    }
    for operator in [Operator::Implies, Operator::Xor] {
        assert_eq!(
            session.construct(operator, &[truth, truth, truth]),
            Err(SessionError::Term(TermError::Arity {
                expected: Arity::Exact(2),
                actual: 3,
            }))
        );
    }
    assert_eq!(
        session.construct(Operator::Ite, &[truth, truth, truth, truth]),
        Err(SessionError::Term(TermError::Arity {
            expected: Arity::Exact(3),
            actual: 4,
        }))
    );
    for operator in [Operator::Implies, Operator::Xor] {
        assert_eq!(
            session.construct(operator, &[truth, a]),
            Err(SessionError::Term(TermError::SortMismatch {
                expected: boolean,
                actual: element,
            }))
        );
    }
    assert_eq!(
        session.construct(Operator::Distinct, &[a, a, truth]),
        Err(SessionError::Term(TermError::SortMismatch {
            expected: element,
            actual: boolean,
        }))
    );
    assert_eq!(
        session.construct(Operator::Ite, &[a, a, a]),
        Err(SessionError::Term(TermError::SortMismatch {
            expected: boolean,
            actual: element,
        }))
    );
    assert_eq!(
        session.construct(Operator::Ite, &[truth, a, truth]),
        Err(SessionError::Term(TermError::SortMismatch {
            expected: element,
            actual: boolean,
        }))
    );
    assert_eq!(session.stats(), baseline);
    assert_eq!(session.query_generation(), generation);
}

#[test]
fn foreign_retired_and_reset_handles_are_rejected_atomically() {
    let mut session = Session::new();
    let mut foreign = Session::new();
    let foreign_term = foreign.bool_const(true).unwrap();
    let baseline = session.stats();
    assert_eq!(
        session.construct(Operator::Ite, &[foreign_term, foreign_term, foreign_term]),
        Err(SessionError::Term(TermError::ForeignContext))
    );
    assert_eq!(session.stats(), baseline);

    session.push(1).unwrap();
    let element = session.declare_sort("Scoped").unwrap();
    let declaration = session.declare("x", &[], element).unwrap();
    let x = session.apply(declaration, &[]).unwrap();
    let condition = session.bool_const(true).unwrap();
    let selected = session
        .construct(Operator::Ite, &[condition, x, x])
        .unwrap();
    session.pop(1).unwrap();
    let baseline = session.stats();
    assert_eq!(
        session.construct(Operator::Distinct, &[selected, selected]),
        Err(SessionError::RetiredSort)
    );
    assert_eq!(
        session.apply(declaration, &[]),
        Err(SessionError::RetiredDeclaration)
    );
    assert_eq!(session.stats(), baseline);

    session.reset().unwrap();
    let baseline = session.stats();
    assert_eq!(
        session.construct(Operator::Ite, &[condition, x, x]),
        Err(SessionError::Term(TermError::StaleHandle))
    );
    assert_eq!(session.stats(), baseline);
}

#[test]
fn query_snapshots_retain_new_operator_support_after_reset() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let element = session.declare_sort("Element").unwrap();
    let a_declaration = session.declare("a", &[], element).unwrap();
    let b_declaration = session.declare("b", &[], element).unwrap();
    let predicate = session.declare("p", &[element], boolean).unwrap();
    let a = session.apply(a_declaration, &[]).unwrap();
    let b = session.apply(b_declaration, &[]).unwrap();
    let proposition = session.apply(predicate, &[a]).unwrap();
    let selected = session
        .construct(Operator::Ite, &[proposition, a, b])
        .unwrap();
    let distinct = session
        .construct(Operator::Distinct, &[a, b, selected])
        .unwrap();
    let implied = session
        .construct(Operator::Implies, &[proposition, distinct])
        .unwrap();
    let xor = session
        .construct(Operator::Xor, &[implied, proposition])
        .unwrap();
    let equality = session.construct(Operator::Equal, &[selected, b]).unwrap();
    let assertion = session.construct(Operator::And, &[xor, equality]).unwrap();
    session.assert(assertion, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.reset().unwrap();

    for term in [
        a,
        b,
        proposition,
        selected,
        distinct,
        implied,
        xor,
        equality,
        assertion,
    ] {
        assert!(snapshot.term(term).is_some());
    }
    assert_eq!(snapshot.term(selected).unwrap().sort, element);
    assert_eq!(
        snapshot.term(selected).unwrap().arguments,
        [proposition, a, b]
    );
    assert_eq!(snapshot.term(distinct).unwrap().arguments, [a, b, selected]);
    assert_eq!(snapshot.term(implied).unwrap().operator, Operator::Implies);
    assert_eq!(snapshot.term(xor).unwrap().operator, Operator::Xor);
    assert_eq!(
        snapshot.declaration(predicate).unwrap().arguments,
        [element]
    );
    assert_eq!(
        snapshot.sort(element).unwrap().name.as_deref(),
        Some("Element")
    );
}
