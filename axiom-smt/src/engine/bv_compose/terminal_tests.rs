use super::tests::{budget, control};
use super::*;
use crate::engine::encode::{certificate_census, set_certificate_fault};
use crate::engine::ir::{BvRootOccurrence, IrArena};
use crate::query::{CancellationToken, CheckLimits};
use crate::term::Context;

fn fixture() -> (BvProblem, BvProblem, BvProblem) {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 1).unwrap();
    let declaration = context.declare("x", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, declaration).unwrap();
    let zero = arena.intern_bv_constant(sort, &[false]).unwrap();
    let one = arena.intern_bv_constant(sort, &[true]).unwrap();
    let left = arena.intern_bv_equal(x, zero).unwrap();
    let right = arena.intern_bv_equal(x, one).unwrap();
    let both = arena.freeze_bv_problem(&[left, right]).unwrap();
    let left = both
        .with_roots(
            vec![BvRootOccurrence {
                ordinal: 0,
                node: left,
            }],
            &control(),
        )
        .unwrap();
    let right = both
        .with_roots(
            vec![BvRootOccurrence {
                ordinal: 0,
                node: right,
            }],
            &control(),
        )
        .unwrap();
    (left, right, both)
}

#[test]
fn bounded_bv_unsat_reaches_the_shared_certificate_finalizer() {
    let (_, _, problem) = fixture();
    let answer = decide_bv(&problem, &budget(), &control()).unwrap();
    assert_eq!(answer, BvOutcome::Unsatisfiable);
    let census = certificate_census();
    assert!(census.lowered_roots > 0);
    assert_eq!(census.final_conflicts, 1);
}

#[test]
fn accepted_encoding_for_another_compile_input_is_refused_and_next_query_recovers() {
    let (expected, other, _) = fixture();
    assert_eq!(expected.epoch(), other.epoch());
    assert_eq!(expected.nodes(), other.nodes());
    let compiled = compile_bv(&other, &budget(), &control()).unwrap();
    assert_eq!(
        check_compiled_for_input(&expected, &compiled, &control()),
        Err(ComposeError::SourceChanged)
    );
    assert!(matches!(
        decide_bv(&expected, &budget(), &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn accepted_bitblast_for_another_payload_is_refused_before_search() {
    let (left, right, _) = fixture();
    let compiled = compile_bv(&left, &budget(), &control()).unwrap();
    let other = compile_bv(&right, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&other.payload).unwrap();
    assert!(matches!(
        decide_checked(&compiled, &accepted, Elimination::Run, &control()),
        Err(ComposeError::PayloadChanged)
    ));
    assert!(matches!(
        check_compiled(&compiled, &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn encoding_certificate_rejection_cannot_become_unsat_and_next_query_recovers() {
    let (_, _, problem) = fixture();
    set_certificate_fault("producer");
    assert!(matches!(
        decide_bv(&problem, &budget(), &control()).unwrap(),
        BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(_))
    ));
    assert_eq!(
        decide_bv(&problem, &budget(), &control()).unwrap(),
        BvOutcome::Unsatisfiable
    );
}

#[test]
fn terminal_certificate_rejection_cannot_become_unsat_and_next_query_recovers() {
    let (_, _, problem) = fixture();
    set_certificate_fault("final-conflict");
    assert!(matches!(
        decide_bv(&problem, &budget(), &control()).unwrap(),
        BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(_))
    ));
    assert_eq!(
        decide_bv(&problem, &budget(), &control()).unwrap(),
        BvOutcome::Unsatisfiable
    );
}

#[test]
fn cancelled_compile_input_binding_refuses_and_later_control_recovers() {
    let (problem, _, _) = fixture();
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert_eq!(
        check_compiled_for_input(&problem, &compiled, &stopped),
        Ok(BvOutcome::Unknown(StopReason::Cancelled))
    );
    assert!(matches!(
        check_compiled_for_input(&problem, &compiled, &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn census_unsat_uses_the_shared_checked_terminal() {
    let (_, _, problem) = fixture();
    let limits = ComposeLimits::for_budget(&budget());
    census::start();
    let answer = census::decide(&problem, &budget(), &limits, &control()).unwrap();
    let _counters = census::take();
    assert_eq!(answer.0, BvOutcome::Unsatisfiable);
    assert_eq!(certificate_census().final_conflicts, 1);
    set_certificate_fault("final-conflict");
    assert!(matches!(
        census::decide(&problem, &budget(), &limits, &control())
            .unwrap()
            .0,
        BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(_))
    ));
}

#[test]
fn an_unsat_disabled_solver_has_no_certified_bv_answer() {
    let (_, _, problem) = fixture();
    let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
    let accepted = check_bit_blast(&compiled.payload).unwrap();
    let mut solver = Solver::new(NoTheory);
    insert_accepted(&compiled, &accepted, &mut solver, &control()).unwrap();
    assert_eq!(
        decide_owned(&compiled, &mut solver, &control()).unwrap(),
        BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(
            crate::certify::TransientCertificateFailure::MISSING_PAYLOAD,
        ),)
    );
    assert_eq!(
        check_compiled(&compiled, &control()).unwrap(),
        BvOutcome::Unsatisfiable
    );
}
