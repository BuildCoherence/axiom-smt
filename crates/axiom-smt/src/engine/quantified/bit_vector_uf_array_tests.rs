use super::*;
use crate::certify::bv_eval::uf::UfRow;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::CheckStatus;

fn run(source: &str) -> (Session, Vec<CheckStatus>) {
    run_in_session(private_session(), source)
}

fn run_in_session(mut session: Session, source: &str) -> (Session, Vec<CheckStatus>) {
    let mut reader = SExprReader::new("quantified-uf-array-search");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        match outcome.kind {
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::Check(check)) => {
                answers.push(session.check_prepared(check).unwrap());
            }
            _ => {}
        }
    }
    (session, answers)
}

#[test]
fn quantified_arrays_without_functions_keep_checked_models_across_scopes() {
    let session = Session::try_with_config(SessionConfig {
        logic: Logic::Abv,
        ..SessionConfig::default()
    })
    .unwrap();
    let (session, answers) = run_in_session(
        session,
        "(declare-const a (Array (_ BitVec 2) (_ BitVec 1)))
         (declare-const b (Array (_ BitVec 2) (_ BitVec 1)))
         (declare-const i (_ BitVec 2))
         (assert (not (exists ((v (_ BitVec 1))) (= (store a i v) b))))
         (check-sat)(push 1)(assert (= a b))(check-sat)(pop 1)(check-sat)",
    );
    assert_eq!(
        answers,
        [CheckStatus::Sat, CheckStatus::Unsat, CheckStatus::Sat]
    );
    assert!(session.current_model_handle().is_some());
}

#[test]
fn scalar_uf_instances_preserve_ground_constraints_and_literal_one() {
    for logic in ["UFBV", "AUFBV"] {
        let (_, answers) = run(&format!(
            "(set-logic {logic})
            (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
            (assert (= (f #x01) #x01))
            (assert (forall ((x (_ BitVec 8)))
                (=> (= x #x01) (= (f x) #x00))))(check-sat)"
        ));
        assert_eq!(answers, [CheckStatus::Unsat]);
    }
}

#[test]
fn joint_word_instances_preserve_the_order_of_noncommutative_operations() {
    for (op, expected) in [("bvor", CheckStatus::Unsat), ("concat", CheckStatus::Sat)] {
        let (_, answers) = run(&format!(
            "(set-logic UFBV)
             (declare-fun a () (_ BitVec 2))
             (declare-fun b () (_ BitVec 3))
             (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
             (assert (= a #b01))
             (assert (= (f a) #b00))
             (assert (forall ((x (_ BitVec 2)) (y (_ BitVec 3)))
               (not (and (= ({op} x #b00) ({op} #b00 a))
                         (= (bvnot b) (bvnot y))))))
             (check-sat)"
        ));
        assert_eq!(answers, [expected], "{op}");
    }
}

#[test]
fn scalar_array_instances_use_checked_reads_and_stores() {
    for assertion in [
        "(forall ((x (_ BitVec 3))) (not (= (select (store a x x) x) x)))",
        "(forall ((x (_ BitVec 3))) (not (= a (store a x (select a x)))))",
    ] {
        let (_, answers) = run(&format!(
            "(set-logic AUFBV)
            (declare-const a (Array (_ BitVec 3) (_ BitVec 3)))
            (assert {assertion})(check-sat)"
        ));
        assert_eq!(answers, [CheckStatus::Unsat], "{assertion}");
    }
}

#[test]
fn finite_uf_and_array_models_are_judged_on_every_original_root() {
    for source in [
        "(set-logic UFBV)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (assert (= (f #b00) #b01))
            (assert (forall ((x (_ BitVec 2))) (= (f x) (f x))))",
        "(set-logic AUFBV)(declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
            (assert (= (select a #b00) #b01))
            (assert (forall ((x (_ BitVec 2)))
                (= (select (store a x (select a x)) x) (select a x))))",
    ] {
        let (session, answers) = run(&format!("{source}(check-sat)"));
        assert_eq!(answers, [CheckStatus::Sat], "{source}");
        assert!(session.current_model_handle().is_some());
    }
}

#[test]
fn false_uf_and_array_defaults_never_publish_sat() {
    for source in [
        "(set-logic UFBV)(declare-fun f ((_ BitVec 3)) (_ BitVec 3))
            (assert (= (f #b011) #b000))
            (assert (forall ((x (_ BitVec 3))) (= (f x) (bvadd x #b001))))",
        "(set-logic AUFBV)(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
            (assert (= (select a #x5) #x6))
            (assert (forall ((x (_ BitVec 4))) (= (select a x) x)))",
    ] {
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_ne!(answers[0], CheckStatus::Sat, "{source}");
    }
}

#[test]
fn uf_proxy_equalities_and_nested_witnesses_never_publish_false_unsat() {
    for source in [
        "(set-logic UFBV)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (declare-const p Bool)(assert (= (f #b01) #b01))
            (assert (= p (forall ((x (_ BitVec 2))) (= (f x) #b00))))",
        "(set-logic UFBV)(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
            (assert (forall ((x (_ BitVec 4)))
                (exists ((y (_ BitVec 4))) (= (f y) x))))",
        "(set-logic AUFBV)(define-sort A () (Array (_ BitVec 2) (_ BitVec 2)))
            (declare-const a A)(declare-fun sel (A (_ BitVec 2)) (_ BitVec 2))
            (assert (forall ((x (_ BitVec 2)))
                (not (= (sel (store a x x) x) x))))",
    ] {
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_ne!(answers[0], CheckStatus::Unsat, "{source}");
    }
}

#[test]
fn array_binders_are_refused_during_elaboration() {
    use crate::command::CommandErrorKind;
    use crate::elaboration::ElaborateErrorKind;

    let (mut session, _) = run("(set-logic AUFBV)");
    let mut reader = SExprReader::new("quantified-array-binder");
    reader
        .feed(
            b"(assert (forall ((a (Array (_ BitVec 1) (_ BitVec 1))))
        (= (select a #b0) (select a #b0))))",
        )
        .unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("an assertion")
    };
    let error = execute(&mut session, form, CheckLimits::default()).unwrap_err();
    assert!(matches!(error.kind, CommandErrorKind::Elaborate(error)
        if matches!(&error.kind, ElaborateErrorKind::BitVector(reason)
            if reason.contains("OutsideLogic") && reason.contains("Array"))));
}

#[test]
fn array_uf_arguments_remain_incomplete() {
    let (_, answers) = run("(set-logic AUFBV)
        (declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
        (declare-fun f ((Array (_ BitVec 1) (_ BitVec 1))) Bool)
        (assert (forall ((x (_ BitVec 1))) (= (f a) (f a))))(check-sat)");
    assert!(matches!(answers[0], CheckStatus::Unknown(_)));
}

#[test]
fn unused_declarations_receive_explicit_total_candidate_defaults() {
    let (mut session, _) = run("(set-logic AUFBV)
        (declare-const c (_ BitVec 2))(declare-const p Bool)
        (declare-const a (Array (_ BitVec 2) (_ BitVec 2)))
        (declare-fun f ((_ BitVec 2)) Bool)
        (assert (forall ((x (_ BitVec 2))) (= x x)))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let Outcome::Candidate { interpretation, .. } =
        solve(&snapshot, &CheckControl::new(&CheckLimits::default()), None)
    else {
        panic!("a total candidate")
    };
    assert_eq!(interpretation.constants.len(), 2);
    assert_eq!(interpretation.arrays.len(), 1);
    assert_eq!(interpretation.functions.len(), 1);
    assert!(interpretation
        .arrays
        .values()
        .all(|value| value.rows.is_empty() && value.default == Value::Word(Word::from_u64(2, 0))));
    assert!(interpretation
        .functions
        .values()
        .all(|value| value.rows.is_empty() && value.default == Value::Bool(false)));
}

#[test]
fn scalar_uf_counterexamples_preserve_fixed_rows_and_off_row_defaults() {
    let (mut session, _) = run("(set-logic UFBV)
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2))) (= (f x) #b01)))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let declaration = snapshot
        .live_declarations()
        .find(|(_, signature)| !signature.arguments.is_empty())
        .unwrap()
        .0;
    let lowering = Lowering::of_query(&snapshot).unwrap();
    let word = |value| Value::Word(Word::from_u64(2, value));
    for (row, default, expected_zero) in [(0, 1, true), (1, 0, false)] {
        let functions = HashMap::from([(
            declaration,
            UfInterpretation {
                rows: vec![UfRow {
                    arguments: vec![word(0)],
                    result: word(row),
                }],
                default: word(default),
            },
        )]);
        let tuple = counterexample(
            &snapshot,
            &lowering,
            AtomId(0),
            &HashMap::new(),
            &functions,
            &HashMap::new(),
            false,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap()
        .unwrap();
        assert_eq!(tuple[0] == word(0), expected_zero);
    }
}

#[test]
fn fixed_binary_uf_rows_require_both_argument_equalities() {
    let (mut session, _) = run("(set-logic UFBV)
        (declare-fun f ((_ BitVec 2) (_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2)) (y (_ BitVec 2))) (= (f x y) #b01)))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let declaration = snapshot
        .live_declarations()
        .find(|(_, signature)| !signature.arguments.is_empty())
        .unwrap()
        .0;
    let lowering = Lowering::of_query(&snapshot).unwrap();
    let word = |value| Value::Word(Word::from_u64(2, value));
    let functions = HashMap::from([(
        declaration,
        UfInterpretation {
            rows: vec![UfRow {
                arguments: vec![word(2), word(3)],
                result: word(0),
            }],
            default: word(1),
        },
    )]);
    let tuple = counterexample(
        &snapshot,
        &lowering,
        AtomId(0),
        &HashMap::new(),
        &functions,
        &HashMap::new(),
        false,
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
    .unwrap();
    assert_eq!(tuple, [word(2), word(3)]);
}

#[test]
fn one_instances_keep_boolean_and_bit_vector_sorts() {
    let (mut session, _) = run("(set-logic UFBV)
        (assert (forall ((p Bool) (x (_ BitVec 8))) (or p (not p))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowering = Lowering::of_query(&snapshot).unwrap();
    assert_eq!(
        one_seeds(&snapshot, &lowering.atoms[0].binders).unwrap(),
        [Value::Bool(true), Value::Word(Word::from_u64(8, 1))]
    );
}

#[test]
fn redeclared_uf_after_pop_does_not_inherit_a_refutation() {
    let (_, answers) = run("(set-logic UFBV)(push 1)
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2))) (not (= (f x) (f x)))))
        (check-sat)(pop 1)
        (declare-fun f ((_ BitVec 2)) (_ BitVec 2))
        (assert (forall ((x (_ BitVec 2))) (= (f x) (f x))))(check-sat)");
    assert_eq!(answers, [CheckStatus::Unsat, CheckStatus::Sat]);
}
