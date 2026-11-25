use super::*;
use crate::certify::quantified::{OriginalClaim, QuantifiedStep};
use crate::query::{Logic, SessionConfig};

fn session(logic: Logic) -> Session {
    Session::try_with_config(SessionConfig {
        logic,
        ..Default::default()
    })
    .unwrap()
}

#[test]
fn a_foreign_ground_receipt_cannot_validate_a_quantified_refutation() {
    let mut source = session(Logic::Bv);
    let sort = source.bit_vector_sort(4).unwrap();
    let variable = source.bound_variable(0, sort).unwrap();
    let equal = source
        .construct(Operator::Equal, &[variable, variable])
        .unwrap();
    let quantified = source.forall(sort, equal).unwrap();
    let id = source.assert(quantified, None).unwrap();
    let capture = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&capture);
    let root = capture
        .original_view()
        .unwrap()
        .assertion(id)
        .unwrap()
        .source
        .unwrap();
    let bound = ClaimNode::Bound { index: 0, sort };
    let claimed = ClaimNode::Forall {
        binders: vec![sort].into_boxed_slice(),
        body: Box::new(ClaimNode::Ground {
            operator: Operator::Equal,
            sort: capture.bool_sort(),
            arguments: vec![bound.clone(), bound].into_boxed_slice(),
        }),
    };
    let facts: Vec<_> = checker
        .step(
            QuantifiedStep::Original(OriginalClaim { root, claimed }),
            &InstanceBudget::default(),
            &control,
        )
        .unwrap()
        .into_iter()
        .collect();
    let ground = checker
        .ground_query(&facts, &InstanceBudget::default(), &control)
        .unwrap();
    let mut foreign = session(Logic::QfBv);
    let falsity = foreign.bool_const(false).unwrap();
    foreign.assert(falsity, None).unwrap();
    let foreign_capture = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
    let receipt =
        crate::session::CheckedQuantifiedBvGround::check(&foreign_capture, &control).unwrap();
    let evidence = BvRefutation {
        _query: ground,
        receipt,
    };
    assert!(!evidence.validates());
    assert!(checker.finalize().is_err());
}

#[test]
fn non_nullary_bv_skolems_are_refused_before_their_fact_is_admitted() {
    use crate::certify::quantified::{QuantifiedStep, SkolemClaim, Witness};
    use crate::term::quantified::OriginalBinderLocation;
    let mut source = session(Logic::Bv);
    let sort = source.bit_vector_sort(4).unwrap();
    let x = source.bound_variable(1, sort).unwrap();
    let y = source.bound_variable(0, sort).unwrap();
    let equal = source.construct(Operator::Equal, &[y, x]).unwrap();
    let exists = source.exists(sort, equal).unwrap();
    let forall = source.forall(sort, exists).unwrap();
    let id = source.assert(forall, None).unwrap();
    let capture = source.prepare_query(&[], CheckLimits::default()).unwrap();
    let view = capture.original_view().unwrap();
    let root = view.assertion(id).unwrap().source.unwrap();
    let bound = ClaimNode::Bound { index: 0, sort };
    let fresh = ClaimNode::Fresh {
        symbol: FreshSymbol(0),
        sort,
        arguments: vec![bound.clone()].into_boxed_slice(),
    };
    let claimed = ClaimNode::Forall {
        binders: vec![sort].into_boxed_slice(),
        body: Box::new(ClaimNode::Ground {
            operator: Operator::Equal,
            sort: capture.bool_sort(),
            arguments: vec![fresh, bound].into_boxed_slice(),
        }),
    };
    let step = QuantifiedStep::SkolemWitness(SkolemClaim {
        assertion_id: id,
        block: OriginalBinderLocation {
            root,
            path: vec![0].into_boxed_slice(),
        },
        witnesses: vec![Witness {
            symbol: FreshSymbol(0),
            dependencies: vec![0].into_boxed_slice(),
            arguments: vec![sort].into_boxed_slice(),
            result: sort,
        }]
        .into_boxed_slice(),
        claimed,
    });
    let mut checker = QuantifiedChecker::new(&capture);
    assert!(matches!(
        checker.step(
            step,
            &InstanceBudget::default(),
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(Verdict::Refused(Refusal::IllFormedFact))
    ));
    assert!(checker.finalize().is_err());
}
