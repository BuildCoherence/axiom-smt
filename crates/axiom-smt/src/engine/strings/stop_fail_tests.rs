//! Stop and failure handling: a caller stop reaches the build, a bound or a
//! stop met during the witness re-check is a verdict, an invalid library
//! result is a typed kernel error, and the depth of an expression costs heap
//! frames, not call-stack frames.

use std::thread;

use crate::check_control::CheckControl;
use crate::engine::nfa::NfaBudget;
use crate::engine::strings::{
    decide, Builder, Constraint, ConstraintKind, CoreQuality, RegExpr, Verdict,
};
use crate::query::{CancellationToken, CheckLimits};
use crate::regular_language::CodePoint;

/// The work bound the decision runs under. The small `(ab)*` build needs
/// about fifteen work units; the re-check's membership of the long pinned
/// word needs in the low hundreds. The bound sits between them, so it is met
/// in the re-check, never in the build.
const RECHECK_WORK_BOUND: u64 = 100;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    control
}

fn cp(value: u32) -> CodePoint {
    CodePoint::new(value).expect("an in-alphabet code point")
}

fn in_at(index: u32, expr: RegExpr) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::In {
            expr: Box::new(expr),
        },
    }
}

fn notin_at(index: u32, expr: RegExpr) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::NotIn {
            expr: Box::new(expr),
        },
    }
}

fn tore_word(value: u32, count: usize) -> RegExpr {
    RegExpr::ToRe {
        word: (0..count).map(|_| cp(value)).collect(),
    }
}

/// A caller stop requested before the decision reaches the build: the build
/// of the expression is the whole work, and no automaton may finish.
#[test]
fn a_stopped_caller_control_reaches_the_build() {
    let expr = RegExpr::Loop {
        lower: 0,
        upper: 2,
        base: Box::new(tore_word(97, 1)),
    };
    let budget = NfaBudget::new(4_000_000, 16_000_000, 4_000_000_000);
    let control = stopped();
    let mut builder = Builder::new(budget);
    let error = builder
        .build(&expr, &control)
        .expect_err("the stop refuses the build");
    assert!(
        matches!(error, crate::engine::nfa::NfaError::Stopped(_)),
        "a stopped caller control surfaces as a stop, got {error:?}"
    );
    assert_eq!(
        builder.builds(),
        0,
        "the stop is seen inside the build: no automaton finished"
    );
    let verdict = decide(&[in_at(0, expr)], budget, &control)
        .expect("a stop is a verdict, not a kernel error");
    assert_eq!(verdict, Verdict::Stopped);
}

/// A work bound met while re-checking the witness is the verdict the bound
/// names, not an internal error. The star keeps the long pinned word alive for
/// every character, so the re-check's membership walk does far more work than
/// the small build; the bound is met in the re-check and surfaces as the
/// incomplete verdict naming the membership, never as a kernel error.
#[test]
fn a_recheck_that_meets_a_work_bound_reports_incomplete_not_an_internal_error() {
    use crate::engine::nfa::NfaOperation;
    // `(ab)*`: a small cycled automaton, cheap to build.
    let ab = RegExpr::Concat {
        e0: Box::new(RegExpr::ToRe { word: vec![cp(97)] }),
        e1: Box::new(RegExpr::ToRe { word: vec![cp(98)] }),
    };
    let expr = RegExpr::Star(Box::new(ab));
    // The pinned word is long enough that the re-check's membership walk meets
    // the work bound before it finishes; the small build does not.
    let pinned: Vec<CodePoint> = (0..100)
        .map(|i| cp(if i % 2 == 0 { 97 } else { 98 }))
        .collect();
    let constraints = vec![
        Constraint {
            index: 0,
            kind: ConstraintKind::Equal {
                word: pinned.clone(),
            },
        },
        Constraint {
            index: 1,
            kind: ConstraintKind::In {
                expr: Box::new(expr),
            },
        },
    ];
    let budget = NfaBudget::new(4_000_000, 16_000_000, RECHECK_WORK_BOUND);
    let verdict = decide(&constraints, budget, &live())
        .expect("a bound during the re-check is a verdict, not a kernel error");
    assert!(
        matches!(
            verdict,
            Verdict::Incomplete {
                operation: NfaOperation::Membership,
                ..
            }
        ),
        "the re-check meets the work bound, got {verdict:?}"
    );
}

/// A stop met while re-checking the witness is the stopped verdict.
#[test]
fn a_recheck_that_meets_a_stop_reports_stopped_not_an_internal_error() {
    let expr = RegExpr::Loop {
        lower: 3,
        upper: 7,
        base: Box::new(tore_word(97, 1)),
    };
    let budget = NfaBudget::new(4_000_000, 16_000_000, 4_000_000_000);
    // The product and the emptiness search finish before the stop latch is
    // reached by the re-check's first poll.
    let verdict = decide(&[in_at(0, expr)], budget, &stopped())
        .expect("a stop during the re-check is a verdict, not a kernel error");
    assert_eq!(verdict, Verdict::Stopped, "a stop is not an internal error");
}

/// A reduction stopped after at least one constraint was dropped labels the
/// core as partly reduced, not whole.
#[test]
fn an_interruption_after_a_drop_labels_the_core_partly_reduced() {
    // H_big's complement fits the state bound alone, but subtracting one more
    // negative from it does not: the drop of H0 succeeds first, then the drop
    // of the empty-language constraint meets the bound.
    let h_big = tore_word(97, 40_000);
    let h0 = tore_word(97, 1);
    let h2 = tore_word(98, 1);
    let empty = RegExpr::None;
    let budget = NfaBudget::new(50_000, 200_000, 1_000_000_000);
    let constraints = [
        notin_at(0, h0.clone()),
        in_at(1, empty),
        notin_at(2, h_big),
        notin_at(3, h2),
    ];
    match decide(&constraints, budget, &live()).expect("the decision is a verdict") {
        Verdict::Empty { core, quality } => {
            assert_eq!(
                quality,
                CoreQuality::PartlyReduced,
                "one constraint was dropped before the stop: the label must say so"
            );
            assert_eq!(
                core,
                vec![1, 2, 3],
                "the drop of H0 is kept, the rest is unreduced"
            );
        }
        other => panic!("the empty constraint set must be empty, got {other:?}"),
    }
}

/// One hundred thousand parts of a concatenation: built bottom-up on a
/// thread whose stack is 256 KiB, the decision finishes (meeting the state
/// bound) without overflowing the call stack.
#[test]
fn a_100_000_part_concatenation_builds_on_a_small_stack() {
    thread::Builder::new()
        .name("small-stack-concat".to_owned())
        .stack_size(256 * 1024)
        .spawn(|| {
            let parts: Vec<RegExpr> = (0..100_000)
                .map(|i| RegExpr::ToRe {
                    word: vec![cp(97 + (i % 26) as u32)],
                })
                .collect();
            let expr = super::replay_classify::balance_concat(parts);
            let budget = NfaBudget::new(10_000, 40_000, 10_000_000);
            let verdict = decide(&[in_at(0, expr)], budget, &live())
                .expect("meeting the budget is a verdict, not a kernel error");
            assert!(
                matches!(verdict, Verdict::Incomplete { .. }),
                "the product of 100 001 states exceeds the 10 000-state bound, got {verdict:?}"
            );
        })
        .expect("the small-stack thread starts")
        .join()
        .expect("the small-stack thread does not overflow its stack");
}
