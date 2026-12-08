use super::*;
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::CheckStatus;

fn source(text: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfUfBv,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("finite domain boundary");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        crate::command::execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

const PREFIX: &str =
    "(declare-sort S 0)(declare-const x S)(declare-const y S)(declare-fun f (S) (_ BitVec 3))";

#[test]
fn native_session_publishes_only_the_checked_congruence_refutation() {
    let (mut session, snapshot) = source(&format!(
        "{PREFIX}(assert (= x y))(assert (distinct (f x) (f y)))"
    ));
    let receipt = refute(&snapshot, &control()).unwrap();
    assert!(receipt.refutes(&snapshot));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert!(session.unsat_evidence_level().is_some());
}

#[test]
fn ite_values_keep_the_original_function_congruence() {
    let (_session, snapshot) = source(&format!(
        "{PREFIX}(declare-const b Bool)(assert (distinct (f (ite b x y)) (ite b (f x) (f y))))"
    ));
    assert!(refute(&snapshot, &control()).is_some());
}

#[test]
fn identities_argument_order_and_boolean_arguments_remain_satisfiable() {
    for body in [
        "(assert (distinct (f x) (g x)))",
        "(assert (distinct x y))(assert (distinct (h x y) (h y x)))",
        "(assert (p x true))(assert (not (p x false)))",
    ] {
        let (_session, snapshot) = source(&format!("{PREFIX}(declare-fun g (S) (_ BitVec 3))(declare-fun h (S S) Bool)(declare-fun p (S Bool) Bool){body}"));
        assert!(refute(&snapshot, &control()).is_none());
    }
}

#[test]
fn domain_size_covers_every_declared_constant() {
    for count in [1, 2, 3, 4, 5, 8, 9] {
        let mut text = "(declare-sort S 0)(declare-fun f (S) Bool)".to_owned();
        for i in 0..count {
            text.push_str(&format!("(declare-const x{i} S)"));
        }
        if count > 1 {
            text.push_str("(assert (distinct");
            for i in 0..count {
                text.push_str(&format!(" x{i}"));
            }
            text.push_str("))");
        }
        text.push_str("(assert (f x0))");
        let (_session, snapshot) = source(&text);
        assert!(refute(&snapshot, &control()).is_none());
    }
}

#[test]
fn distinct_opaque_sorts_and_distinct_functions_do_not_collapse() {
    let (_session, snapshot) = source("(declare-sort S 0)(declare-sort T 0)(declare-const x S)(declare-const y T)(declare-fun f (S) Bool)(declare-fun g (T) Bool)(assert (f x))(assert (not (g y)))");
    assert!(refute(&snapshot, &control()).is_none());
}

#[test]
fn opaque_producing_functions_never_receive_the_constant_bound() {
    let (_session, snapshot) = source("(declare-sort S 0)(declare-const x S)(declare-fun next (S) S)(assert (distinct x (next x) (next (next x))))");
    assert!(refute(&snapshot, &control()).is_none());
}

#[test]
fn receipts_reject_foreign_recaptures_and_retired_scopes() {
    let text = format!("{PREFIX}(assert (= x y))(assert (distinct (f x) (f y)))");
    let (mut session, snapshot) = source(&text);
    let receipt = refute(&snapshot, &control()).unwrap();
    let recaptured = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(!receipt.refutes(&recaptured));
    let (_other, foreign) = source(&text);
    assert!(!receipt.refutes(&foreign));
    let (mut scoped, snapshot) = source(&format!("(push 1){text}"));
    let receipt = refute(&snapshot, &control()).unwrap();
    scoped.pop(1).unwrap();
    assert!(!receipt.refutes(&snapshot));
}

#[test]
fn stopped_and_work_exhausted_queries_produce_no_receipt() {
    let (_session, snapshot) = source(&format!(
        "{PREFIX}(assert (= x y))(assert (distinct (f x) (f y)))"
    ));
    assert!(refute(&snapshot, &control().within_work(1)).is_none());
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(refute(&snapshot, &stopped).is_none());
    let timed = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        cancellation: None,
    });
    assert!(refute(&snapshot, &timed).is_none());
}

#[test]
fn assumptions_and_array_logics_do_not_enter_the_encoding() {
    let (mut session, _) = source(&format!(
        "{PREFIX}(declare-const p Bool)(assert (= (f x) #b000))"
    ));
    let p = session.lookup_declaration("p").unwrap();
    let p = session.apply(p, &[]).unwrap();
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    assert!(refute(&snapshot, &control()).is_none());
    let mut arrays = Session::try_with_config(SessionConfig {
        logic: Logic::QfAufbv,
        ..Default::default()
    })
    .unwrap();
    let snapshot = arrays.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(refute(&snapshot, &control()).is_none());
}

#[test]
fn shared_terms_do_not_bypass_the_existing_depth_limit() {
    let (mut session, _) = source(
        "(declare-sort S 0)(declare-const x S)(declare-fun f (S) Bool)(declare-const b Bool)",
    );
    let x = session.lookup_declaration("x").unwrap();
    let x = session.apply(x, &[]).unwrap();
    let f = session.lookup_declaration("f").unwrap();
    let shared = session.apply(f, &[x]).unwrap();
    let b = session.lookup_declaration("b").unwrap();
    let b = session.apply(b, &[]).unwrap();
    session.assert(shared, None).unwrap();
    session.assert(b, None).unwrap();
    let mut root = session.construct(Operator::Not, &[shared]).unwrap();
    for _ in 0..crate::certify::quantified_eval::bit_vector::MAX_DEPTH {
        root = session.construct(Operator::Implies, &[b, root]).unwrap();
    }
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(refute(&snapshot, &control()).is_none());
}

#[test]
fn intermediate_bit_vector_sorts_come_from_captured_descriptors() {
    let (_session, snapshot) = source("(declare-sort S 0)(declare-const x S)(declare-const y S)(declare-fun f (S) (_ BitVec 8))(assert (= x y))(assert (distinct ((_ extract 3 0) (f x)) ((_ extract 3 0) (f y))))");
    assert!(refute(&snapshot, &control()).is_some());
}

#[test]
fn an_encoded_native_receipt_cannot_be_replaced_by_a_foreign_one() {
    let (_session, snapshot) = source(&format!(
        "{PREFIX}(assert (= x y))(assert (distinct (f x) (f y)))"
    ));
    let mut receipt = refute(&snapshot, &control()).unwrap();
    let foreign = refute(&snapshot, &control()).unwrap();
    let original = std::mem::replace(&mut receipt.receipt, foreign.receipt);
    assert!(!receipt.refutes(&snapshot));
    receipt.receipt = original;
    assert!(receipt.refutes(&snapshot));
}
