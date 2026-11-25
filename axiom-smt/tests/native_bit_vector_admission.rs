use axiom_smt::command::{execute, CommandOutcomeKind};
use axiom_smt::definition::{define_fun, TemplateOperator};
use axiom_smt::elaboration::{elaborate, elaborate_assertion};
use axiom_smt::query::{CancellationToken, CheckLimits, Logic, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{CheckStatus, Session, SessionError, UnknownReason};
use axiom_smt::term::{BitVectorOperator as B, Operator, Term};

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("bit-vector.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form")
    };
    form
}

fn bv_session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

fn command(session: &mut Session, text: &str) {
    assert!(matches!(
        execute(session, form(text), CheckLimits::default())
            .unwrap()
            .kind,
        CommandOutcomeKind::Applied(_)
    ));
}

fn term(session: &mut Session, text: &str) -> Term {
    elaborate(session, form(text)).unwrap().term
}

fn descriptor(session: &Session, term: Term) -> axiom_smt::term::BitVectorDescriptor {
    let Operator::BitVector(operation) = session.term(term).unwrap().operator else {
        panic!("explicit bit-vector operator")
    };
    session.bit_vector_descriptor(operation).unwrap()
}

#[test]
fn exact_literals_and_extreme_widths_round_trip_without_width_allocation() {
    let mut session = bv_session();
    for (text, decimal, width) in [
        ("#b00101", "5", 5),
        ("#x00ff", "255", 16),
        (
            "(_ bv1267650600228229401496703205376 101)",
            "1267650600228229401496703205376",
            101,
        ),
        ("(_ bv1 4294967295)", "1", u32::MAX),
    ] {
        let literal = term(&mut session, text);
        let view = descriptor(&session, literal);
        assert_eq!(view.literal.as_deref(), Some(decimal));
        assert_eq!(view.width, Some(width));
        assert_eq!(
            session
                .bit_vector_width(session.term_sort(literal).unwrap())
                .unwrap(),
            Some(width)
        );
        assert_eq!(session.bit_vector_literal(decimal, width).unwrap(), literal);
    }
    let binary = term(&mut session, "#b1111");
    assert_eq!(binary, term(&mut session, "#xf"));
    assert_eq!(binary, term(&mut session, "(_ bv15 4)"));
}

#[test]
fn exact_literal_limb_boundaries_preserve_value_and_atomic_fit_checks() {
    let mut session = bv_session();
    for exponent in [63u32, 64, 65, 127, 128, 129] {
        let power = rug::Integer::from(1) << exponent;
        for offset in [-1, 0, 1] {
            let mut value = power.clone();
            value += offset;
            let decimal = value.to_string();
            let width = value.significant_bits();
            let literal = session.bit_vector_literal(&decimal, width).unwrap();
            let metadata = descriptor(&session, literal);
            assert_eq!(metadata.literal.as_deref(), Some(decimal.as_str()));
            assert_eq!(metadata.width, Some(width));
            assert_eq!(
                session
                    .bit_vector_literal(&format!("00{decimal}"), width)
                    .unwrap(),
                literal
            );
            assert_eq!(
                term(&mut session, &format!("(_ bv{decimal} {width})")),
                literal
            );
            let before = (session.stats(), session.query_generation());
            assert!(session.bit_vector_literal(&decimal, width - 1).is_err());
            assert_eq!((session.stats(), session.query_generation()), before);
        }
    }
    let zero = session.bit_vector_literal("000", 1).unwrap();
    assert_eq!(descriptor(&session, zero).literal.as_deref(), Some("0"));
}

#[test]
fn indexed_operator_identity_and_order_survive_native_and_snapshot_round_trip() {
    let mut session = bv_session();
    command(&mut session, "(declare-const x (_ BitVec 8))");
    let x = session
        .apply(session.lookup_declaration("x").unwrap(), &[])
        .unwrap();
    for (text, operator, width) in [
        ("((_ extract 6 2) x)", B::Extract(6, 2), 5),
        ("((_ zero_extend 3) x)", B::ZeroExtend(3), 11),
        ("((_ sign_extend 3) x)", B::SignExtend(3), 11),
        ("((_ repeat 3) x)", B::Repeat(3), 24),
        ("((_ rotate_left 17) x)", B::RotateLeft(17), 8),
        ("((_ rotate_right 17) x)", B::RotateRight(17), 8),
        ("((_ zero_extend 0) x)", B::ZeroExtend(0), 8),
        ("((_ rotate_right 0) x)", B::RotateRight(0), 8),
    ] {
        let built = term(&mut session, text);
        let view = descriptor(&session, built);
        assert_eq!(view.operator, Some(operator));
        assert_eq!(view.width, Some(width));
        assert_eq!(
            session.term(built).unwrap().arguments().collect::<Vec<_>>(),
            vec![x]
        );
        assert_eq!(session.bit_vector_apply(operator, &[x]).unwrap(), built);
        let equality = session.construct(Operator::Equal, &[built, built]).unwrap();
        session.push(1).unwrap();
        session.assert(equality, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let Operator::BitVector(operation) = snapshot.term(built).unwrap().operator else {
            panic!("typed snapshot")
        };
        assert_eq!(snapshot.bit_vector_descriptor(operation), Some(&view));
        assert_eq!(snapshot.bit_vector_width(view.result), Some(width));
        session.pop(1).unwrap();
    }
}

#[test]
fn invalid_width_index_sort_and_operator_leave_session_unchanged() {
    let mut session = bv_session();
    command(&mut session, "(declare-const x (_ BitVec 8))");
    command(&mut session, "(declare-const p Bool)");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    for text in [
        "(_ bv256 8)",
        "(_ bv0 0)",
        "(_ bv0 4294967296)",
        "((_ extract 8 0) x)",
        "((_ extract 1 2) x)",
        "((_ repeat 0) x)",
        "((_ zero_extend 4294967295) x)",
        "((_ repeat 4294967295) x)",
        "(bvadd x #b1)",
        "(bvadd x p)",
        "(bvadd x)",
        "(bv2nat x)",
        "((_ int2bv 8) p)",
        "((_ rotate 1) x)",
        "(select x x)",
        "(forall ((y (_ BitVec 8))) (= x y))",
    ] {
        let before = (
            session.stats(),
            session.query_generation(),
            session.check_status(),
        );
        assert!(elaborate(&mut session, form(text)).is_err(), "{text}");
        assert_eq!(
            (
                session.stats(),
                session.query_generation(),
                session.check_status()
            ),
            before,
            "{text}"
        );
    }
    for text in [
        "(declare-const bad (_ BitVec 0))",
        "(declare-const bad (_ BitVec 4294967296))",
        "(declare-const bad (Array Bool Bool))",
        "(declare-fun bad ((_ BitVec 8)) Bool)",
        "(declare-const bvadd (_ BitVec 3))",
        "(declare-const x (_ BitVec 91))",
        "(define-sort Bad () (_ BitVec 0))",
        "(define-sort Bool () (_ BitVec 91))",
        "(declare-sort Bad 0)",
        "(assert #b1)",
        "(assert (! (= #b0 #b0) :named p))",
        "(check-sat-assuming (#b0))",
    ] {
        let before = (
            session.stats(),
            session.query_generation(),
            session.check_status(),
        );
        assert!(
            execute(&mut session, form(text), CheckLimits::default()).is_err(),
            "{text}"
        );
        assert_eq!(
            (
                session.stats(),
                session.query_generation(),
                session.check_status()
            ),
            before,
            "{text}"
        );
    }
    let before = (session.stats(), session.query_generation());
    assert!(elaborate_assertion(&mut session, form("#b1")).is_err());
    assert_eq!((session.stats(), session.query_generation()), before);
    let corrected = term(&mut session, "#b0");
    assert_eq!(
        descriptor(&session, corrected).literal.as_deref(),
        Some("0")
    );
    let refusal = execute(
        &mut session,
        form("(declare-sort Bad 0)"),
        CheckLimits::default(),
    )
    .unwrap_err();
    assert_eq!(
        refusal.kind,
        axiom_smt::command::CommandErrorKind::InvalidSort
    );
}

#[test]
fn native_invalid_bv_construction_and_wrong_logic_are_atomic() {
    let mut session = bv_session();
    let before = session.stats();
    assert!(session.bit_vector_sort(0).is_err());
    assert_eq!(session.stats(), before);
    let x = session.bit_vector_literal("3", 2).unwrap();
    let y = session.bit_vector_literal("1", 1).unwrap();
    for (operator, arguments) in [
        (B::Extract(2, 0), vec![x]),
        (B::Repeat(0), vec![x]),
        (B::ZeroExtend(u32::MAX), vec![x]),
        (B::Add, vec![x, y]),
        (B::Add, vec![]),
        (B::Equal, vec![x, x, y]),
        (B::Subtract, vec![x, x, x]),
    ] {
        let before = (session.stats(), session.query_generation());
        assert!(session.bit_vector_apply(operator, &arguments).is_err());
        assert_eq!((session.stats(), session.query_generation()), before);
    }
    for (decimal, width) in [
        ("4", 2),
        ("-1", 8),
        ("+1", 8),
        ("x", 8),
        ("0", 0),
        ("1_0", 8),
        (" 1", 8),
        ("1 ", 8),
        ("", 8),
    ] {
        let before = session.stats();
        assert!(session.bit_vector_literal(decimal, width).is_err());
        assert_eq!(session.stats(), before);
    }
    let mut uf = Session::new();
    let before = uf.stats();
    assert!(uf.bit_vector_sort(8).is_err());
    assert!(uf.bit_vector_literal("0", 8).is_err());
    assert_eq!(uf.stats(), before);
    uf.push(1).unwrap();
    let retired_sort = uf.declare_sort("U").unwrap();
    uf.pop(1).unwrap();
    assert!(uf.bit_vector_width(retired_sort).is_err());
    let word = session.bit_vector_sort(8).unwrap();
    let before = session.stats();
    assert!(session.declare("f", &[word], word).is_err());
    assert!(session.declare("bvadd", &[], word).is_err());
    assert!(session.declare_sort("U").is_err());
    assert_eq!(session.stats(), before);
}

#[test]
fn bounded_bv_checks_decide_false_and_assumptions_and_recover_after_stop() {
    let mut session = bv_session();
    for false_assertion in [false, true] {
        if false_assertion {
            let false_term = session.bool_const(false).unwrap();
            session.assert(false_term, None).unwrap();
        }
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            if false_assertion {
                CheckStatus::Unsat
            } else {
                CheckStatus::Sat
            }
        );
        assert_eq!(session.current_model_handle().is_none(), false_assertion);
    }
    session.reset_assertions().unwrap();
    command(&mut session, "(declare-const p Bool)");
    let p = session
        .apply(session.lookup_declaration("p").unwrap(), &[])
        .unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    session.push(1).unwrap();
    assert_eq!(
        session.check(&[p, not_p], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    session.pop(1).unwrap();
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    assert_eq!(session.check_prepared(prepared).unwrap(), CheckStatus::Sat);
    let cancel = CancellationToken::new();
    cancel.cancel();
    assert!(matches!(
        session
            .check(
                &[],
                CheckLimits {
                    cancellation: Some(cancel),
                    ..CheckLimits::default()
                }
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(_))
    ));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn proof_configuration_rejects_bv_explicitly_and_preserves_reset_state() {
    let config = SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Enabled,
    };
    assert!(matches!(
        Session::try_with_config(config),
        Err(SessionError::UnsupportedProofLogic(Logic::QfBv))
    ));
    let mut session = bv_session();
    command(&mut session, "(declare-const x (_ BitVec 7))");
    let before = (
        session.stats(),
        session.query_generation(),
        session.config(),
    );
    assert_eq!(
        session.reset_with_config(config),
        Err(SessionError::UnsupportedProofLogic(Logic::QfBv))
    );
    assert_eq!(
        (
            session.stats(),
            session.query_generation(),
            session.config()
        ),
        before
    );
}

#[test]
fn definitions_lets_aliases_and_signed_operator_identity_use_shared_preparation() {
    let mut session = bv_session();
    command(&mut session, "(define-sort Word () (_ BitVec 8))");
    command(&mut session, "(declare-const x Word)");
    define_fun(
        &mut session,
        form("(define-fun extend ((v Word)) (_ BitVec 12) ((_ sign_extend 4) v))"),
    )
    .unwrap();
    define_fun(
        &mut session,
        form("(define-fun twice ((v Word)) (_ BitVec 24) ((_ repeat 2) (extend v)))"),
    )
    .unwrap();
    define_fun(
        &mut session,
        form("(define-fun thrice ((v Word)) (_ BitVec 72) ((_ repeat 3) (twice v)))"),
    )
    .unwrap();
    let third = term(&mut session, "(thrice x)");
    assert_eq!(descriptor(&session, third).width, Some(72));
    let value = term(&mut session, "(let ((v x)) (twice v))");
    assert_eq!(descriptor(&session, value).operator, Some(B::Repeat(2)));
    assert_eq!(descriptor(&session, value).width, Some(24));
    let child = session.term(value).unwrap().arguments().next().unwrap();
    assert_eq!(descriptor(&session, child).operator, Some(B::SignExtend(4)));
    for text in [
        "(bogus bad () Bool true)",
        "(|define-fun| bad () Bool true)",
        "(define-fun bad ((a Word) (a Word)) Word a)",
        "(define-fun bad ((a Word)) Word ((_ extract 9 0) a))",
        "(define-fun bad ((a Word)) Word (bv2nat a))",
        "(define-fun bad ((a Word)) Bool (bvadd a a))",
    ] {
        let before = (session.stats(), session.query_generation());
        assert!(define_fun(&mut session, form(text)).is_err(), "{text}");
        assert_eq!(
            (session.stats(), session.query_generation()),
            before,
            "{text}"
        );
    }
    let duplicate = define_fun(
        &mut session,
        form("(define-fun bad ((a Word) (a Word)) Word a)"),
    )
    .unwrap_err();
    assert!(matches!(
        duplicate.kind,
        axiom_smt::definition::DefinitionErrorKind::DuplicateParameter(_)
    ));
    let (source, _) = elaborate_assertion(&mut session, form("(= (twice x) (twice x))")).unwrap();
    session.assert_elaborated(source, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

fn commands(session: &mut Session, text: &str) {
    let mut reader = SExprReader::new("commands.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(axiom_smt::command::CommandRequest::SetLogic(logic)) =
            outcome.kind
        {
            session.set_logic(logic).unwrap();
        }
    }
}

#[test]
fn every_admitted_operator_round_trips_through_the_public_elaborator() {
    let mut names = std::collections::BTreeSet::new();
    for (row, line) in include_str!("fixtures/bv-text/hand.tsv")
        .lines()
        .enumerate()
    {
        let fields: Vec<_> = line.split('\t').collect();
        let mut session = bv_session();
        commands(&mut session, fields[0]);
        let source = elaborate(&mut session, form(fields[1])).unwrap();
        assert_eq!(source.original, form(fields[1]), "row {row}");
        let view = session.term(source.term).unwrap();
        let name = match view.operator {
            Operator::BitVector(operation) => {
                let metadata = session.bit_vector_descriptor(operation).unwrap();
                metadata.operator.map_or("literal", B::name)
            }
            Operator::BoolConst(_) => "literal",
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Xor => "xor",
            Operator::Implies => "=>",
            Operator::Equal => "=",
            Operator::Distinct => "distinct",
            Operator::Ite => "ite",
            Operator::Apply(_) => panic!("fixture root is an operator"),
        };
        assert_eq!(name, fields[4], "row {row}: {}", fields[1]);
        if name != "literal" {
            names.insert(name);
        }
        assert_eq!(
            session.bit_vector_width(view.sort).unwrap(),
            if fields[2] == "Bool" {
                None
            } else {
                Some(fields[3].parse().unwrap())
            },
            "row {row}"
        );
    }
    assert_eq!(names.len(), 51);
}

#[test]
fn reader_fixtures_preserve_typed_refusals_and_admit_standard_push() {
    for (row, line) in include_str!("fixtures/bv-text/malformed.tsv")
        .lines()
        .enumerate()
    {
        let script = line.split('\t').next().unwrap();
        let mut session = bv_session();
        let mut reader = SExprReader::new("malformed.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        let mut refused = false;
        loop {
            let next = reader.next_form();
            let form = match next {
                Ok(ReadOutcome::Item(form)) => form,
                Err(_) => {
                    refused = true;
                    break;
                }
                _ => break,
            };
            let before = (
                session.stats(),
                session.query_generation(),
                session.check_status(),
            );
            match execute(&mut session, form, CheckLimits::default()) {
                Ok(_) => {}
                Err(_) => {
                    assert_eq!(
                        (
                            session.stats(),
                            session.query_generation(),
                            session.check_status()
                        ),
                        before,
                        "row {row}"
                    );
                    refused = true;
                    break;
                }
            }
        }
        if script == "(set-logic QF_BV)(push 1)" {
            assert!(!refused);
            assert_eq!(session.stats().scopes, 2);
        } else {
            assert!(refused, "row {row}: {script}");
        }
    }
}

#[test]
fn snapshots_keep_exact_literal_and_unused_definition_metadata_after_reset() {
    let mut session = bv_session();
    define_fun(
        &mut session,
        form("(define-fun constant () (_ BitVec 100) (_ bv123456789012345678901 100))"),
    )
    .unwrap();
    let definition = session
        .definition(session.lookup_definition("constant").unwrap())
        .unwrap();
    let TemplateOperator::Core(Operator::BitVector(operation)) =
        definition.template.nodes[definition.template.root].operator
    else {
        panic!("literal definition")
    };
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let metadata = snapshot.bit_vector_descriptor(operation).unwrap().clone();
    session.reset().unwrap();
    assert_eq!(snapshot.bit_vector_descriptor(operation), Some(&metadata));
    assert_eq!(metadata.literal.as_deref(), Some("123456789012345678901"));
    assert_eq!(metadata.width, Some(100));
    assert!(session.bit_vector_descriptor(operation).is_err());
    assert_eq!(
        session.construct(Operator::BitVector(operation), &[]),
        Err(SessionError::Term(
            axiom_smt::term::TermError::InvalidBitVector
        ))
    );
    let mut other = bv_session();
    assert!(other
        .construct(Operator::BitVector(operation), &[])
        .is_err());
    other.bit_vector_literal("0", 8).unwrap();
    assert!(other.bit_vector_descriptor(operation).is_err());
}

include!("support/bit_vector_admission_protocol.rs");
