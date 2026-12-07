use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn full_refinement_retains_receipt_and_original_support() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(declare-const b Bool)\
                  (assert b)(assert (>= x 1))(assert (<= x 0))(check-sat)";
    let control = control();
    let binding = Rc::new(());
    let (row, receipt, support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control.clone(),
        binding.clone(),
    );
    assert_eq!(row.outcome, Outcome::Unsat);
    let receipt = receipt.expect("Full refutation");
    assert!(receipt.verifies(&binding, &control));
    let support = support.expect("original assertion support");
    assert!(support.contains(&1));
    assert!(support.contains(&2));
    assert!(support.iter().all(|position| *position < 3));
}

#[test]
fn full_refinement_sat_has_no_receipt_or_support() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)";
    let (row, receipt, support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control(),
        Rc::new(()),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert!(receipt.is_none());
    assert!(support.is_none());
}

#[test]
fn full_receipt_rejects_foreign_query() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let control = control();
    let binding = Rc::new(());
    let (row, receipt, support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control.clone(),
        binding.clone(),
    );
    assert_eq!(row.outcome, Outcome::Unsat);
    assert_eq!(support, Some(vec![0]));
    let receipt = receipt.expect("Full refutation");
    assert!(!receipt.verifies(&Rc::new(()), &control));
    assert!(receipt.verifies(&binding, &control));
}

#[test]
fn full_refinement_stop_publishes_no_receipt() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    let (row, receipt, support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control,
        Rc::new(()),
    );
    assert!(!matches!(row.outcome, Outcome::Unsat));
    assert!(receipt.is_none());
    assert!(support.is_none());
}

#[test]
fn full_support_maps_occurrences_and_refuses_unknown_owners() {
    let sources = [
        RowSource::Definition,
        RowSource::Root(2),
        RowSource::Root(0),
        RowSource::Root(1),
    ];
    assert_eq!(
        full_support(&[0, 1, 2, 1, 3], &sources, 3, &control()),
        Ok(vec![0, 1, 2])
    );
    for (positions, sources, originals) in [
        (vec![1], vec![RowSource::Root(0)], 1),
        (vec![0], vec![RowSource::Root(1)], 1),
        (
            vec![0],
            vec![RowSource::Lemma {
                record: 0,
                clause: 0,
            }],
            1,
        ),
    ] {
        assert!(matches!(
            full_support(&positions, &sources, originals, &control()),
            Err(Outcome::Defect(_))
        ));
    }
}

#[test]
fn full_refutation_obeys_original_relaxation_binding() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let mut full = FullObservation {
        binding: Rc::new(()),
        receipt: None,
        support: None,
        nonlinear: None,
    };
    let binding = |_: &Originals, _: &CheckControl| {
        Err(Failure::Refused(Refusal::RelaxationBinding {
            reason: "originals differ".into(),
        }))
    };
    let row = run_mode_with_full(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control(),
        Limits::corpus(),
        false,
        None,
        Some(&binding),
        Some(&[]),
        Some(&mut full),
        None,
        None,
        IntegerSearch::Ordinary,
    );
    assert!(matches!(
        row.outcome,
        Outcome::Refused(Refusal::RelaxationBinding { .. })
    ));
    assert!(full.receipt.is_none());
    assert!(full.support.is_none());
}

#[test]
fn full_publication_observes_cancellation_after_proof_acceptance() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let mut full = FullObservation {
        binding: Rc::new(()),
        receipt: None,
        support: None,
        nonlinear: None,
    };
    let binding = |_: &Originals, _: &CheckControl| {
        token.cancel();
        Ok(())
    };
    let row = run_mode_with_full(
        &mut source.as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        control.clone(),
        Limits::corpus(),
        false,
        None,
        Some(&binding),
        Some(&[]),
        Some(&mut full),
        None,
        None,
        IntegerSearch::Ordinary,
    );
    assert!(full.receipt.is_some());
    let (row, receipt, support) = finish_full(row, full, &control);
    assert_eq!(row.outcome, Outcome::Stopped(StopReason::Cancelled));
    assert!(receipt.is_none());
    assert!(support.is_none());
}

#[test]
fn full_publication_refuses_a_sibling_round_receipt_for_identical_originals() {
    let source = "(set-logic QF_LIA)(assert false)(check-sat)";
    let control = control();
    let first_binding = Rc::new(());
    let second_binding = Rc::new(());
    let (first_row, first_receipt, first_support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control.clone(),
        first_binding.clone(),
    );
    let (second_row, second_receipt, second_support) = run_refinement_full(
        &mut source.as_bytes(),
        RealSyntaxLogic::QfLia,
        control.clone(),
        second_binding.clone(),
    );
    assert_eq!(first_row.outcome, Outcome::Unsat);
    assert_eq!(second_row.outcome, Outcome::Unsat);
    assert_eq!(first_support, second_support);
    assert!(first_receipt
        .as_ref()
        .unwrap()
        .verifies(&first_binding, &control));
    assert!(second_receipt
        .as_ref()
        .unwrap()
        .verifies(&second_binding, &control));
    let (row, receipt, support) = finish_full(
        second_row,
        FullObservation {
            binding: second_binding,
            receipt: first_receipt,
            support: first_support,
            nonlinear: None,
        },
        &control,
    );
    assert!(matches!(row.outcome, Outcome::Defect(_)));
    assert!(receipt.is_none());
    assert!(support.is_none());
}
