use std::collections::HashMap;

use axiom_smt::elaboration::{elaborate, ElaborateErrorKind, ElaboratedTerm, UnsupportedTerm};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use axiom_smt::session::{Session, SessionError};
use axiom_smt::term::{Arity, Declaration, Operator, Term, TermError};

fn form(source: &str) -> SExpr {
    let mut reader = SExprReader::new("term.smt2");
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Value {
    Bool(bool),
    Elem(u8),
}

fn evaluate(
    session: &Session,
    term: Term,
    constants: &HashMap<Declaration, Value>,
    predicate: Declaration,
    function: Declaration,
) -> Value {
    let view = session.term(term).unwrap();
    let arguments: Vec<_> = view
        .arguments()
        .map(|child| evaluate(session, child, constants, predicate, function))
        .collect();
    match view.operator {
        Operator::BitVector(_) => unreachable!("QF_UF fixture"),
        Operator::BoolConst(value) => Value::Bool(value),
        Operator::Apply(declaration) if declaration == predicate => {
            Value::Bool(!boolean(arguments[0]))
        }
        Operator::Apply(declaration) if declaration == function => {
            Value::Elem((element(arguments[0]) + 1) % 3)
        }
        Operator::Apply(declaration) => constants[&declaration],
        Operator::Equal => Value::Bool(arguments[0] == arguments[1]),
        Operator::Distinct => Value::Bool(
            arguments
                .iter()
                .enumerate()
                .all(|(index, left)| arguments[index + 1..].iter().all(|right| left != right)),
        ),
        Operator::Not => Value::Bool(!boolean(arguments[0])),
        Operator::And => Value::Bool(arguments.iter().copied().all(boolean)),
        Operator::Or => Value::Bool(arguments.iter().copied().any(boolean)),
        Operator::Implies => Value::Bool(!boolean(arguments[0]) || boolean(arguments[1])),
        Operator::Xor => Value::Bool(boolean(arguments[0]) ^ boolean(arguments[1])),
        Operator::Ite => {
            if boolean(arguments[0]) {
                arguments[1]
            } else {
                arguments[2]
            }
        }
    }
}

fn boolean(value: Value) -> bool {
    let Value::Bool(value) = value else {
        panic!("expected Boolean")
    };
    value
}

fn element(value: Value) -> u8 {
    let Value::Elem(value) = value else {
        panic!("expected element")
    };
    value
}

#[test]
fn core_chain_and_associative_forms_match_independent_truth_tables() {
    let mut session = Session::new();
    let boolean_sort = session.bool_sort();
    let a = session.declare("a", &[], boolean_sort).unwrap();
    let b = session.declare("b", &[], boolean_sort).unwrap();
    let c = session.declare("c", &[], boolean_sort).unwrap();
    let d = session.declare("d", &[], boolean_sort).unwrap();
    let predicate = session.declare("p", &[boolean_sort], boolean_sort).unwrap();
    let sort = session.declare_sort("S").unwrap();
    let function = session.declare("f", &[sort], sort).unwrap();

    let implies = lower(&mut session, "(=> a b c d)");
    let xor = lower(&mut session, "(xor a b c d)");
    let equality = lower(&mut session, "(= a b c d)");
    let conjunction = lower(&mut session, "(and a b c d)");
    let disjunction = lower(&mut session, "(or a b c d)");
    let bool_distinct = lower(&mut session, "(distinct a b c)");
    let bool_uf = lower(&mut session, "(p a)");

    for bits in 0..16 {
        let values = [bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0];
        let constants = HashMap::from([
            (a, Value::Bool(values[0])),
            (b, Value::Bool(values[1])),
            (c, Value::Bool(values[2])),
            (d, Value::Bool(values[3])),
        ]);
        let result = |term| boolean(evaluate(&session, term, &constants, predicate, function));
        let [a, b, c, d] = values;
        assert_eq!(result(implies.term), !a || (!b || (!c || d)));
        assert_eq!(result(xor.term), a ^ b ^ c ^ d);
        assert_eq!(result(equality.term), a == b && b == c && c == d);
        assert_eq!(result(conjunction.term), a && b && c && d);
        assert_eq!(result(disjunction.term), a || b || c || d);
        assert_eq!(result(bool_distinct.term), a != b && a != c && b != c);
        assert_eq!(result(bool_uf.term), !a);
    }
}

#[test]
fn pairwise_distinct_ite_and_uninterpreted_functions_keep_sorts() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    let boolean_sort = session.bool_sort();
    let a = session.declare("a", &[], boolean_sort).unwrap();
    let x = session.declare("x", &[], sort).unwrap();
    let y = session.declare("y", &[], sort).unwrap();
    let z = session.declare("z", &[], sort).unwrap();
    let function = session.declare("f", &[sort], sort).unwrap();
    let predicate = session.declare("p", &[boolean_sort], boolean_sort).unwrap();
    let distinct = lower(&mut session, "(distinct x y z)");
    let conditional = lower(&mut session, "(ite a (f x) y)");
    let boolean_ite = lower(&mut session, "(ite a true false)");
    assert_eq!(session.term_sort(distinct.term), Ok(boolean_sort));
    assert_eq!(session.term_sort(conditional.term), Ok(sort));
    assert_eq!(session.term_sort(boolean_ite.term), Ok(boolean_sort));

    for first in 0..3 {
        for second in 0..3 {
            for third in 0..3 {
                for flag in [false, true] {
                    let constants = HashMap::from([
                        (x, Value::Elem(first)),
                        (y, Value::Elem(second)),
                        (z, Value::Elem(third)),
                        (a, Value::Bool(flag)),
                    ]);
                    assert_eq!(
                        evaluate(&session, distinct.term, &constants, predicate, function),
                        Value::Bool(first != second && first != third && second != third)
                    );
                    assert_eq!(
                        evaluate(&session, conditional.term, &constants, predicate, function),
                        Value::Elem(if flag { (first + 1) % 3 } else { second })
                    );
                    assert_eq!(
                        evaluate(&session, boolean_ite.term, &constants, predicate, function),
                        Value::Bool(flag)
                    );
                }
            }
        }
    }
}

#[test]
fn owned_lowering_map_preserves_spans_and_declarations_after_retirement() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let boolean = session.bool_sort();
    let a = session.declare("a", &[], boolean).unwrap();
    let b = session.declare("b", &[], boolean).unwrap();
    let c = session.declare("c", &[], boolean).unwrap();
    let result = lower(&mut session, "  (and a b c)");
    assert_eq!(result.original.span.source.as_ref(), "term.smt2");
    assert_eq!(
        (result.original.span.start, result.original.span.end),
        (2, 13)
    );
    assert_eq!(result.steps.len(), 5);
    assert_eq!(result.steps.last().unwrap().term, result.term);
    assert_eq!(result.declarations.len(), 3);
    assert_eq!(
        result
            .declarations
            .iter()
            .map(|resolved| (resolved.source.start, resolved.declaration))
            .collect::<Vec<_>>(),
        vec![(7, a), (9, b), (11, c)]
    );
    assert_eq!(
        result
            .steps
            .iter()
            .map(|step| (step.source.start, step.source.end))
            .collect::<Vec<_>>(),
        vec![(7, 8), (9, 10), (11, 12), (2, 13), (2, 13)]
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.term(result.term).err(),
        Some(SessionError::RetiredDeclaration)
    );
    assert_eq!(result.declarations[0].declaration, a);
    assert_eq!(result.original.span.source.as_ref(), "term.smt2");
    assert!(matches!(result.original.kind, SExprKind::List(_)));
}

#[test]
fn quoted_symbols_resolve_but_reserved_syntax_is_rejected() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let quoted = session.declare("let", &[], boolean).unwrap();
    assert_eq!(
        session.declare("true", &[], boolean),
        Err(SessionError::DuplicateDeclaration(String::from("true")))
    );
    let quoted_let = lower(&mut session, "|let|");
    let built_in_true = lower(&mut session, "true");
    assert_eq!(
        session.term(quoted_let.term).unwrap().operator,
        Operator::Apply(quoted)
    );
    assert_eq!(
        session.term(built_in_true.term).unwrap().operator,
        Operator::BoolConst(true)
    );
    let error = elaborate(&mut session, form("let")).unwrap_err();
    assert_eq!(
        error.kind,
        ElaborateErrorKind::Unsupported(UnsupportedTerm::Let)
    );
    assert_eq!((error.span.start, error.span.end), (0, 3));
}

#[test]
fn late_errors_rollback_terms_and_next_form_still_elaborates() {
    let mut session = Session::new();
    let sort = session.declare_sort("S").unwrap();
    session.declare("x", &[], sort).unwrap();
    let before = session.stats();
    let generation = session.query_generation();
    let cases = [
        "(and true missing)",
        "(not true false)",
        "(not x)",
        "(= true true x)",
        "(ite true x false)",
    ];
    for source in cases {
        let error = elaborate(&mut session, form(source)).unwrap_err();
        assert_eq!(error.span.source.as_ref(), "term.smt2");
        assert_eq!(session.stats(), before, "state changed for {source}");
        assert_eq!(session.query_generation(), generation);
    }
    let unknown = elaborate(&mut session, form("missing")).unwrap_err();
    assert_eq!(
        unknown.kind,
        ElaborateErrorKind::UnknownSymbol("missing".into())
    );
    let arity = elaborate(&mut session, form("(and true)")).unwrap_err();
    assert_eq!(
        arity.kind,
        ElaborateErrorKind::Arity {
            expected: Arity::AtLeast(2),
            actual: 1
        }
    );
    assert_eq!(session.stats(), before);
    let first = lower(&mut session, "(and true false)");
    let second = lower(&mut session, "(and true false)");
    assert_eq!(first.term, second.term);
}

#[test]
fn unsupported_qf_uf_forms_have_explicit_categories_and_locations() {
    let mut session = Session::new();
    let before = session.stats();
    let generation = session.query_generation();
    for (source, kind) in [
        ("(define-fun f () Bool true)", UnsupportedTerm::Definition),
        ("(! true :named n)", UnsupportedTerm::Annotation),
        ("((_ f 1) true)", UnsupportedTerm::IndexedIdentifier),
        ("(_ char #x41)", UnsupportedTerm::IndexedIdentifier),
        ("((_ re.^ 2) re.none)", UnsupportedTerm::IndexedIdentifier),
        (
            "((_ re.loop 3 2) re.none)",
            UnsupportedTerm::IndexedIdentifier,
        ),
        ("((as f Bool) true)", UnsupportedTerm::QualifiedIdentifier),
        ("(forall ((x Bool)) x)", UnsupportedTerm::Quantifier),
        ("123", UnsupportedTerm::Literal),
        ("#b01", UnsupportedTerm::Literal),
        ("\"a\"", UnsupportedTerm::Literal),
    ] {
        let error = elaborate(&mut session, form(source)).unwrap_err();
        assert_eq!(
            error.kind,
            ElaborateErrorKind::Unsupported(kind),
            "{source}"
        );
        assert_eq!(error.span.source.as_ref(), "term.smt2");
        assert!(error.span.end <= source.len());
        assert_eq!(session.stats(), before, "state changed for {source}");
        assert_eq!(session.query_generation(), generation, "{source}");
    }
    assert_eq!(
        elaborate(&mut session, form("()")).unwrap_err().kind,
        ElaborateErrorKind::EmptyApplication
    );
    assert_eq!(
        elaborate(&mut session, form("(true)")).unwrap_err().kind,
        ElaborateErrorKind::Arity {
            expected: Arity::Exact(0),
            actual: 0
        }
    );
}

#[test]
fn bare_core_names_cannot_resolve_as_native_nullary_declarations() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    for name in ["not", "and", "or", "=>", "xor", "=", "distinct", "ite"] {
        assert_eq!(
            session.declare(name, &[], boolean),
            Err(SessionError::DuplicateDeclaration(name.to_owned()))
        );
    }
    let before = session.stats();
    for (name, expected) in [
        ("not", Arity::Exact(1)),
        ("and", Arity::AtLeast(2)),
        ("or", Arity::AtLeast(2)),
        ("=>", Arity::AtLeast(2)),
        ("xor", Arity::AtLeast(2)),
        ("=", Arity::AtLeast(2)),
        ("distinct", Arity::AtLeast(2)),
        ("ite", Arity::Exact(3)),
    ] {
        let error = elaborate(&mut session, form(name)).unwrap_err();
        assert_eq!(
            error.kind,
            ElaborateErrorKind::Arity {
                expected,
                actual: 0
            }
        );
        assert_eq!((error.span.start, error.span.end), (0, name.len()));
        assert_eq!(session.stats(), before);
    }
    assert_eq!(
        elaborate(&mut session, form("(false true)"))
            .unwrap_err()
            .kind,
        ElaborateErrorKind::Arity {
            expected: Arity::Exact(0),
            actual: 1
        }
    );
}

#[test]
fn deep_reader_form_is_accepted_before_next_form() {
    let depth = 4096;
    let mut reader = SExprReader::new("deep.smt2");
    let source = format!("{}true{} false ", "(not ".repeat(depth), ")".repeat(depth));
    reader.feed(source.as_bytes()).unwrap();
    let mut session = Session::new();
    let first = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected deep form, got {other:?}"),
    };
    let deep = elaborate(&mut session, first).unwrap();
    assert_eq!(deep.original.span.source.as_ref(), "deep.smt2");
    assert_eq!(session.term(deep.term).unwrap().operator, Operator::Not);
    let second = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("expected next form, got {other:?}"),
    };
    let result = elaborate(&mut session, second).unwrap();
    assert_eq!(
        session.term(result.term).unwrap().operator,
        Operator::BoolConst(false)
    );
}

#[test]
fn foreign_and_retired_native_results_remain_checked() {
    let mut first = Session::new();
    let second = Session::new();
    first.push(1).unwrap();
    let boolean = first.bool_sort();
    let declaration = first.declare("q", &[], boolean).unwrap();
    let result = lower(&mut first, "q");
    assert_eq!(result.declarations[0].declaration, declaration);
    assert_eq!(
        second.term(result.term).err(),
        Some(SessionError::Term(TermError::ForeignContext))
    );
    first.pop(1).unwrap();
    assert_eq!(
        first.term(result.term).err(),
        Some(SessionError::RetiredDeclaration)
    );
    assert_eq!(result.declarations[0].declaration, declaration);
}
