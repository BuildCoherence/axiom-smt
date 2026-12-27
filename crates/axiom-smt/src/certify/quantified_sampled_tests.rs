#![cfg(test)]
//! Boundary tests for quantified sampled-instance admission.
//! Parent hooks via `mod quantified_sampled_tests;` in certify/mod.rs.

use super::*;
use crate::certify::bv_eval::{Value, Word};
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;

const BITVEC65_ASSERT: &str = "(assert (forall ((x (_ BitVec 65))) (= x x)))";
const MIXED_ASSERT: &str =
    "(assert (forall ((b Bool) (x (_ BitVec 65))) (= (ite b x (_ bv0 65)) x)))";

fn capture(input: &str) -> (Session, QuerySnapshot) {
    capture_in(input, Logic::Bv)
}

fn capture_in(input: &str, logic: Logic) -> (Session, QuerySnapshot) {
    let mut session = Session::try_with_config(SessionConfig {
        logic,
        ..Default::default()
    })
    .unwrap();
    let mut reader = SExprReader::new("sampled-kernel");
    reader.feed(input.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        crate::command::execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

#[test]
fn zero_guards_bind_the_capture_and_respect_negative_occurrences() {
    let input = "(declare-const a (Array (_ BitVec 4) (_ BitVec 8)))
                 (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
                 (assert (= (f (select a #x0)) #x12))
                 (assert (or (forall ((x (_ BitVec 4)) (b Bool))
                    (or b (distinct (f (select a x)) #x12)))
                    (forall ((x (_ BitVec 8))) (distinct x #x00))))";
    let (_session, snapshot) = capture_in(input, Logic::Aufbv);
    let control = CheckControl::new(&CheckLimits::default());
    let budget = InstanceBudget::default();
    let proof = QuantifiedChecker::refute_at_zero(&snapshot, &budget, &control).unwrap();
    assert!(proof.has_bv_receipt() && proof.refutes(&snapshot));
    let (_other, copy) = capture_in(input, Logic::Aufbv);
    assert!(!proof.refutes(&copy));
    assert!(
        QuantifiedChecker::refute_at_zero(&copy, &InstanceBudget { nodes: 1 }, &control).is_none()
    );
    for source in [
        "(assert (not (forall ((x (_ BitVec 4))) (= x #x0))))",
        "(assert (forall ((x (_ BitVec 4))) (= x x)))
         (assert (not (forall ((x (_ BitVec 4))) (= x #x0))))",
        "(assert (forall ((x (_ BitVec 4))) (exists ((y (_ BitVec 4))) (= x y))))",
    ] {
        let (_session, snapshot) = capture_in(source, Logic::Aufbv);
        assert!(QuantifiedChecker::refute_at_zero(&snapshot, &budget, &control).is_none());
    }
}

fn claim_for(snapshot: &QuerySnapshot, values: Vec<Value>) -> SampledInstanceClaim {
    let view = snapshot.original_view().unwrap();
    let assertion = view.assertions().next().unwrap();
    SampledInstanceClaim {
        assertion_id: assertion.id,
        block: OriginalBinderLocation {
            root: assertion.source.unwrap(),
            path: Box::new([]),
        },
        vector: values.into_boxed_slice(),
    }
}

fn word65_one() -> Value {
    Value::Word(Word::from_u64(65, 1))
}

fn admit_with(snapshot: &QuerySnapshot, claim: SampledInstanceClaim) -> Result<FactId, Verdict> {
    let mut checker = QuantifiedChecker::new(snapshot);
    checker.admit_sampled_instance(
        claim,
        &InstanceBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
}

#[test]
fn welltyped_word65_is_accepted() {
    let (_session, snapshot) = capture(BITVEC65_ASSERT);
    let claim = claim_for(&snapshot, vec![word65_one()]);
    assert!(admit_with(&snapshot, claim).is_ok());
}

#[test]
fn bitvec65_claims_with_wrong_shape_are_rejected() {
    for vector in [
        Vec::<Value>::new(),
        vec![Value::Bool(true)],
        vec![Value::Word(Word::from_u64(64, 1))],
    ] {
        let (_session, snapshot) = capture(BITVEC65_ASSERT);
        let claim = claim_for(&snapshot, vector);
        assert!(admit_with(&snapshot, claim).is_err());
    }
}

#[test]
fn foreign_claim_is_rejected() {
    let (_a, snapshot_a) = capture(BITVEC65_ASSERT);
    let (_b, snapshot_b) = capture("(assert (forall ((y (_ BitVec 32))) (= y y)))");
    let claim = claim_for(&snapshot_b, vec![Value::Word(Word::from_u64(32, 1))]);
    assert!(admit_with(&snapshot_a, claim).is_err());
}

#[test]
fn mixed_bool_outer_bitvec65_inner_accepted_and_swapped_rejected() {
    let (_session, snapshot) = capture(MIXED_ASSERT);
    let claim = claim_for(&snapshot, vec![Value::Bool(false), word65_one()]);
    assert!(admit_with(&snapshot, claim).is_ok());
    let (_session2, snapshot2) = capture(MIXED_ASSERT);
    let claim2 = claim_for(&snapshot2, vec![word65_one(), Value::Bool(false)]);
    assert!(admit_with(&snapshot2, claim2).is_err());
}

const FALSE_FORALL: &str = "(assert (forall ((x (_ BitVec 65))) (= x (_ bv0 65))))";

#[test]
fn checked_samples_refute_only_the_original_capture() {
    let (_session, snapshot) = capture(FALSE_FORALL);
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&snapshot);
    let fact = checker
        .admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    let query = checker
        .ground_query(&[fact], &InstanceBudget::default(), &control)
        .unwrap();
    checker.ground_bv_refuted(query, &control).unwrap();
    let proof = checker.finalize().unwrap();
    assert!(proof.has_bv_receipt());
    assert!(proof.refutes(&snapshot));
    let (_other_session, other) = capture(FALSE_FORALL);
    assert!(!proof.refutes(&other));
}

#[test]
fn a_satisfiable_sample_never_becomes_a_refutation() {
    let (_session, snapshot) = capture(BITVEC65_ASSERT);
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&snapshot);
    let fact = checker
        .admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    let query = checker
        .ground_query(&[fact], &InstanceBudget::default(), &control)
        .unwrap();
    assert!(checker.ground_bv_refuted(query, &control).is_err());
    assert!(checker.finalize().is_err());
}

#[test]
fn a_foreign_ground_query_cannot_supply_the_receipt() {
    let (_session, snapshot) = capture(FALSE_FORALL);
    let control = CheckControl::new(&CheckLimits::default());
    let mut first = QuantifiedChecker::new(&snapshot);
    let fact = first
        .admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    let query = first
        .ground_query(&[fact], &InstanceBudget::default(), &control)
        .unwrap();
    let mut other = QuantifiedChecker::new(&snapshot);
    let own = other
        .admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    let _own_query = other
        .ground_query(&[own], &InstanceBudget::default(), &control)
        .unwrap();
    assert!(other.ground_bv_refuted(query, &control).is_err());
    assert!(other.finalize().is_err());
}

#[test]
fn a_popped_sample_fact_cannot_authorize_unsat() {
    let (_session, snapshot) = capture(FALSE_FORALL);
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&snapshot);
    checker.push();
    let fact = checker
        .admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    let query = checker
        .ground_query(&[fact], &InstanceBudget::default(), &control)
        .unwrap();
    checker.pop().unwrap();
    assert!(checker.ground_bv_refuted(query, &control).is_err());
    assert!(checker.finalize().is_err());
}

#[test]
fn sample_admission_respects_zero_budget_and_timeout() {
    let (_session, snapshot) = capture(FALSE_FORALL);
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert!(matches!(
        checker.admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget { nodes: 0 },
            &control
        ),
        Err(Verdict::Incomplete { .. })
    ));
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..Default::default()
    };
    let timed = CheckControl::new(&limits);
    let mut checker = QuantifiedChecker::new(&snapshot);
    assert!(matches!(
        checker.admit_sampled_instance(
            claim_for(&snapshot, vec![word65_one()]),
            &InstanceBudget::default(),
            &timed
        ),
        Err(Verdict::Stopped(_))
    ));
}

#[test]
fn cached_sample_subtrees_preserve_original_depth() {
    let (_session, seed) = capture("(assert true)");
    let boolean = seed.bool_sort();
    let mut builder = crate::query::quantified::QuantifiedFixtureBuilder::new(&seed).unwrap();
    let variable = builder.bound(&[boolean], 0).unwrap();
    let mut shared = variable;
    for _ in 0..300 {
        shared = builder.ground(Operator::Not, boolean, &[shared]).unwrap();
    }
    let mut deep = shared;
    for _ in 0..301 {
        deep = builder.ground(Operator::Not, boolean, &[deep]).unwrap();
    }
    let body = builder
        .ground(Operator::Or, boolean, &[shared, deep])
        .unwrap();
    let root = builder
        .quantifier(&[], OriginalKind::Forall, &[boolean], body)
        .unwrap();
    builder.assertion(seed.assertions()[0].id, root).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let snapshot = builder.finish(&control).unwrap();
    let mut checker = QuantifiedChecker::new(&snapshot);
    let fact = checker
        .admit_sampled_instance(
            claim_for(&snapshot, vec![Value::Bool(true)]),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap();
    assert!(checker
        .ground_query(&[fact], &InstanceBudget::default(), &control)
        .is_err());
    assert!(checker.finalize().is_err());
}
