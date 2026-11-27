use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::reader::{ReadOutcome, SExprReader};

fn capture(source: &str) -> (Session, QuerySnapshot) {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Bv,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("symbolic-model");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(snapshot)) = outcome.kind {
            return (session, snapshot.snapshot().unwrap().clone());
        }
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

fn check(source: &str) -> Result<Evaluation, Failure> {
    let (_session, snapshot) = capture(source);
    validate(
        &snapshot,
        &Interpretation::default(),
        &CheckControl::new(&CheckLimits::default()),
        1_000_000,
    )
}

#[test]
fn original_binder_order_and_nested_quantifiers_are_preserved() {
    for body in [
        "(forall ((x (_ BitVec 16))) (= x x))",
        "(forall ((x (_ BitVec 16)) (y (_ BitVec 13))) (or (= x x) (= y #b0000000000000)))",
        "(forall ((x (_ BitVec 2))) (exists ((y (_ BitVec 2))) (= y x)))",
        "(forall ((x (_ BitVec 16))) (forall ((x (_ BitVec 13))) (= x x)))",
        "(forall ((x (_ BitVec 2))) (exists ((y (_ BitVec 3))) (= ((_ extract 1 0) y) x)))",
    ] {
        assert!(check(&format!("(assert {body})")).is_ok(), "{body}");
    }
    for body in [
        "(forall ((x (_ BitVec 16))) (= x #x0000))",
        "(forall ((x (_ BitVec 1))) (exists ((y (_ BitVec 1))) (= x #b0)))",
        "(forall ((x (_ BitVec 1))) (exists ((y (_ BitVec 1))) (and (= x y) (not (= x y)))))",
        "(forall ((x (_ BitVec 16))) (not (= ((_ extract 15 8) x) ((_ extract 15 8) x))))",
    ] {
        assert!(check(&format!("(assert {body})")).is_err(), "{body}");
    }
}

#[test]
fn all_original_roots_and_assumption_polarities_are_checked() {
    assert!(check("(assert (forall ((x (_ BitVec 16))) (= x x)))(assert false)").is_err());
    for (assumption, value, accepted) in [
        ("p", false, false),
        ("(not p)", true, false),
        ("(not p)", false, true),
    ] {
        let (_session, snapshot) = capture(&format!("(declare-const p Bool)(assert (forall ((x (_ BitVec 16))) (= x x)))(check-sat-assuming ({assumption}))"));
        let declaration = snapshot.live_declarations().next().unwrap().0;
        let mut interpretation = Interpretation::default();
        interpretation
            .constants
            .insert(declaration, Value::Bool(value));
        assert_eq!(
            validate(
                &snapshot,
                &interpretation,
                &CheckControl::new(&CheckLimits::default()),
                1_000_000
            )
            .is_ok(),
            accepted,
            "{assumption}: {value}"
        );
    }
}

#[test]
fn fixed_constants_keep_full_values_and_symbol_identity() {
    let (_session, snapshot) = capture("(declare-const |0| (_ BitVec 128))(assert (forall ((x (_ BitVec 16))) (= |0| #x80000000000000000000000000000001)))");
    let declaration = snapshot.live_declarations().next().unwrap().0;
    let mut interpretation = Interpretation::default();
    let value = rug::Integer::from_str_radix("80000000000000000000000000000001", 16).unwrap();
    interpretation.constants.insert(
        declaration,
        Value::Word(Word::try_from_int(128, value).unwrap()),
    );
    let control = CheckControl::new(&CheckLimits::default());
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_ok());
    assert!(crate::model::certify_quantified_interpretation(
        snapshot.clone(),
        &interpretation,
        &[],
        &control
    )
    .is_ok());
    interpretation.constants.insert(
        declaration,
        Value::Word(Word::try_from_u64(128, 0).unwrap()),
    );
    assert!(crate::model::certify_quantified_interpretation(
        snapshot.clone(),
        &interpretation,
        &[],
        &control
    )
    .is_err());
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
    interpretation
        .constants
        .insert(declaration, Value::Bool(true));
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
    interpretation.constants.clear();
    assert!(validate(&snapshot, &interpretation, &control, 1_000_000).is_err());
}

#[test]
fn symbolic_validation_obeys_stop_and_node_budgets() {
    let (_session, snapshot) = capture("(assert (forall ((x (_ BitVec 16))) (= x x)))");
    assert!(matches!(
        validate(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&CheckLimits::default()),
            0
        ),
        Err(Failure::Budget)
    ));
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    assert!(matches!(
        validate(
            &snapshot,
            &Interpretation::default(),
            &CheckControl::new(&limits),
            1_000_000
        ),
        Err(Failure::Stopped(_))
    ));
}

#[test]
fn refutation_only_search_does_not_reenter_symbolic_validation() {
    let (_session, snapshot) = capture("(assert (forall ((x (_ BitVec 16))) (= x x)))");
    assert!(crate::engine::quantified::bit_vector::refute(
        &snapshot,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_none());
}

#[test]
fn symbolic_validation_keeps_uf_and_array_interpretations_outside_its_domain() {
    for logic in [Logic::UfBv, Logic::Aufbv] {
        let mut session = Session::try_with_config(SessionConfig {
            logic,
            ..Default::default()
        })
        .unwrap();
        let sort = session.bit_vector_sort(16).unwrap();
        let bound = session.bound_variable(0, sort).unwrap();
        let body = session.construct(Operator::Equal, &[bound, bound]).unwrap();
        let assertion = session.forall(sort, body).unwrap();
        session.assert(assertion, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            validate(
                &snapshot,
                &Interpretation::default(),
                &CheckControl::new(&CheckLimits::default()),
                1_000_000
            ),
            Err(Failure::Unsupported)
        ));
    }
}
