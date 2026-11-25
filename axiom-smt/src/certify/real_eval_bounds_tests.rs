//! The deep and bounded cases: a long stack walk, a shared subterm whose
//! tree form is exponential, each bound exhausted, and a stopped control
//! that is its own outcome.

use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn empty_model() -> RealModel {
    RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    }
}

fn numeral(value: &str) -> RealNode {
    RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse(value).unwrap()),
    }
}

fn roots(node: u32) -> RealRoots {
    RealRoots {
        assertions: Box::new([RealRoot { node, position: 0 }]),
        assumptions: Box::new([]),
    }
}

fn fresh_control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn a_hundred_thousand_deep_sum_walks_on_a_quarter_megabyte_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut nodes = vec![numeral("1")];
            for _ in 0..100_000 {
                let top = (nodes.len() - 1) as u32;
                nodes.push(RealNode {
                    kind: RealNodeKind::Add,
                    sort: RealSort::Real,
                    args: Box::new([top, 0]),
                    constant: None,
                });
            }
            let total = (nodes.len() - 1) as u32;
            nodes.push(numeral("100001"));
            let equal = RealNode {
                kind: RealNodeKind::Equal,
                sort: RealSort::Boolean,
                args: Box::new([total, (nodes.len() - 1) as u32]),
                constant: None,
            };
            nodes.push(equal);
            let table: Vec<RealNode> = nodes;
            let root: u32 = (table.len() - 1) as u32;
            evaluate_originals(
                &table,
                &roots(root),
                &empty_model(),
                &RealLimits::unbounded(),
                &fresh_control(),
            )
        })
        .unwrap();
    let verdict = handle.join().unwrap();
    match verdict {
        RealEvaluation::Decided(verdict) => {
            assert_eq!(verdict.assertions, vec![true].into_boxed_slice());
        }
        other => panic!("expected a decision, found {other:?}"),
    }
}

#[test]
fn a_shared_subterm_stays_inside_the_node_bound_though_its_tree_is_exponential() {
    // d_0 = 1, d_i = d_{i-1} + d_{i-1}: forty doublings. The tree form has
    // 2^40 nodes; the table has forty-two.
    let mut nodes = vec![numeral("1")];
    for _ in 0..40 {
        let top = (nodes.len() - 1) as u32;
        nodes.push(RealNode {
            kind: RealNodeKind::Add,
            sort: RealSort::Real,
            args: Box::new([top, top]),
            constant: None,
        });
    }
    let total = (nodes.len() - 1) as u32;
    nodes.push(numeral("1099511627776")); // 2^40
    let equal = RealNode {
        kind: RealNodeKind::Equal,
        sort: RealSort::Boolean,
        args: Box::new([total, (nodes.len() - 1) as u32]),
        constant: None,
    };
    nodes.push(equal);
    let table: Vec<RealNode> = nodes;
    let root: u32 = (table.len() - 1) as u32;
    let limits = RealLimits {
        unique_nodes: 50,
        rational_bits: usize::MAX,
    };
    match evaluate_originals(
        &table,
        &roots(root),
        &empty_model(),
        &limits,
        &fresh_control(),
    ) {
        RealEvaluation::Decided(verdict) => {
            assert_eq!(verdict.assertions, vec![true].into_boxed_slice());
        }
        other => panic!("the shared subterm must evaluate once, found {other:?}"),
    }
}

#[test]
fn the_rational_bit_bound_is_exhausted_with_no_partial_result() {
    let mut nodes = vec![numeral("3")];
    for _ in 0..60 {
        let top = (nodes.len() - 1) as u32;
        nodes.push(RealNode {
            kind: RealNodeKind::Mul,
            sort: RealSort::Real,
            args: Box::new([top, 0]),
            constant: None,
        });
    }
    let total = (nodes.len() - 1) as u32;
    nodes.push(numeral("1"));
    let equal = RealNode {
        kind: RealNodeKind::Equal,
        sort: RealSort::Boolean,
        args: Box::new([total, (nodes.len() - 1) as u32]),
        constant: None,
    };
    nodes.push(equal);
    let table: Vec<RealNode> = nodes;
    let root: u32 = (table.len() - 1) as u32;
    let limits = RealLimits {
        unique_nodes: usize::MAX,
        rational_bits: 50,
    };
    match evaluate_originals(
        &table,
        &roots(root),
        &empty_model(),
        &limits,
        &fresh_control(),
    ) {
        RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound,
            operation,
            node,
        }) => {
            assert_eq!(bound, RealBound::RationalBits(50));
            assert_eq!(operation, RealNodeKind::Mul);
            assert!(node > 0, "the bound trips inside the product chain");
        }
        other => panic!("expected the bit bound, found {other:?}"),
    }
}

#[test]
fn the_unique_node_bound_is_exhausted_when_the_table_is_longer() {
    let mut nodes = vec![numeral("1")];
    for _ in 0..5 {
        let top = (nodes.len() - 1) as u32;
        nodes.push(RealNode {
            kind: RealNodeKind::Add,
            sort: RealSort::Real,
            args: Box::new([top, 0]),
            constant: None,
        });
    }
    nodes.push(numeral("6"));
    nodes.push(RealNode {
        kind: RealNodeKind::Equal,
        sort: RealSort::Boolean,
        args: Box::new([5, 6]),
        constant: None,
    });
    let root: u32 = (nodes.len() - 1) as u32;
    let limits = RealLimits {
        unique_nodes: 3,
        rational_bits: usize::MAX,
    };
    match evaluate_originals(
        &nodes,
        &roots(root),
        &empty_model(),
        &limits,
        &fresh_control(),
    ) {
        RealEvaluation::Incomplete(RealIncomplete::BoundExhausted { bound, node, .. }) => {
            assert_eq!(bound, RealBound::UniqueNodes(3));
            assert_eq!(node, 3);
        }
        other => panic!("expected the node bound, found {other:?}"),
    }
}

#[test]
fn a_stopped_control_is_stopped_never_a_bound() {
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let nodes = vec![numeral("1")];
    let limits = RealLimits {
        unique_nodes: 0,
        rational_bits: 0,
    };
    assert_eq!(
        evaluate_originals(&nodes, &roots(0), &empty_model(), &limits, &control),
        RealEvaluation::Stopped(StopReason::Cancelled)
    );
}

#[derive(Clone, Copy)]
enum ModelValidationLoop {
    Values,
    Exceptional,
}

fn model_validation_stops(
    sort: RealSort,
    site: ModelValidationLoop,
    slot: usize,
    reason: StopReason,
) {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let real_zero = RealEvalValue::Real(RealRational::parse("0").unwrap());
    let int_zero = RealEvalValue::Int(Integer::from(0));
    let (value_count, stop_poll) = match site {
        ModelValidationLoop::Values => (3 * POLL_INTERVAL, slot + 2),
        // Three exceptional operators fit inside one poll interval. Align
        // the preceding values so the control is polled at the chosen entry.
        ModelValidationLoop::Exceptional => (POLL_INTERVAL - 1 - slot, 2),
    };
    let primary = match sort {
        RealSort::Real => real_zero.clone(),
        RealSort::Int => int_zero.clone(),
        _ => panic!("expected a numeric model"),
    };
    let mut values = vec![primary; value_count];
    let primary_index = match site {
        ModelValidationLoop::Values => 0,
        ModelValidationLoop::Exceptional => {
            values[0] = real_zero;
            values[1] = int_zero;
            if sort == RealSort::Real {
                0
            } else {
                1
            }
        }
    };
    let exceptional: Box<[RealExceptionalInterpretation]> = match site {
        ModelValidationLoop::Values => Box::new([]),
        ModelValidationLoop::Exceptional => vec![
            RealExceptionalInterpretation {
                operator: RealExceptionalOperator::Division,
                rows: Box::new([]),
                default: 0,
            },
            RealExceptionalInterpretation {
                operator: RealExceptionalOperator::IntegerDivision,
                rows: Box::new([]),
                default: 1,
            },
            RealExceptionalInterpretation {
                operator: RealExceptionalOperator::IntegerModulus,
                rows: Box::new([]),
                default: 1,
            },
        ]
        .into_boxed_slice(),
    };
    let model = RealModel {
        symbols: Box::new([RealSymbol {
            name: "x".into(),
            argument_sorts: Box::new([]),
            result_sort: sort,
        }]),
        values: values.into_boxed_slice(),
        symbol_values: Box::new([Some(primary_index)]),
        interpretations: Box::new([None]),
        exceptional,
    };
    let nodes = [
        RealNode {
            kind: RealNodeKind::Variable(0),
            sort,
            args: Box::new([]),
            constant: None,
        },
        RealNode {
            kind: RealNodeKind::Equal,
            sort: RealSort::Boolean,
            args: Box::new([0, 0]),
            constant: None,
        },
    ];
    assert_eq!(
        evaluate_originals(
            &nodes,
            &roots(1),
            &model,
            &RealLimits::unbounded(),
            &fresh_control(),
        ),
        RealEvaluation::Decided(RealVerdict {
            assertions: Box::new([true]),
            assumptions: Box::new([]),
            first_false: None,
        }),
    );

    let reads = Rc::new(Cell::new(0));
    let clock_reads = Rc::clone(&reads);
    let cancellation = CancellationToken::new();
    let clock_cancellation = cancellation.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            cancellation: Some(cancellation),
            timeout: Some(Duration::from_secs(1)),
        },
        move || {
            let poll = clock_reads.get() + 1;
            clock_reads.set(poll);
            if reason == StopReason::Cancelled && poll == stop_poll - 1 {
                clock_cancellation.cancel();
            }
            if reason == StopReason::TimedOut && poll == stop_poll {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert_eq!(
        evaluate_originals(
            &nodes,
            &roots(1),
            &model,
            &RealLimits::unbounded(),
            &control
        ),
        RealEvaluation::Stopped(reason),
    );
    let expected_reads = if reason == StopReason::Cancelled {
        stop_poll - 1
    } else {
        stop_poll
    };
    assert_eq!(reads.get(), expected_reads);
}

#[test]
fn real_model_validation_stops_values_first_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        0,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_values_first_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        0,
        StopReason::TimedOut,
    );
}

#[test]
fn real_model_validation_stops_values_middle_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        1,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_values_middle_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        1,
        StopReason::TimedOut,
    );
}

#[test]
fn real_model_validation_stops_values_last_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        2,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_values_last_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Values,
        2,
        StopReason::TimedOut,
    );
}

#[test]
fn real_model_validation_stops_exceptional_first_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        0,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_exceptional_first_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        0,
        StopReason::TimedOut,
    );
}

#[test]
fn real_model_validation_stops_exceptional_middle_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        1,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_exceptional_middle_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        1,
        StopReason::TimedOut,
    );
}

#[test]
fn real_model_validation_stops_exceptional_last_cancelled() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        2,
        StopReason::Cancelled,
    );
}

#[test]
fn real_model_validation_stops_exceptional_last_timedout() {
    model_validation_stops(
        RealSort::Real,
        ModelValidationLoop::Exceptional,
        2,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_values_first_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        0,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_values_first_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        0,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_values_middle_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        1,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_values_middle_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        1,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_values_last_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        2,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_values_last_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Values,
        2,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_exceptional_first_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        0,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_exceptional_first_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        0,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_exceptional_middle_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        1,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_exceptional_middle_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        1,
        StopReason::TimedOut,
    );
}

#[test]
fn int_model_validation_stops_exceptional_last_cancelled() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        2,
        StopReason::Cancelled,
    );
}

#[test]
fn int_model_validation_stops_exceptional_last_timedout() {
    model_validation_stops(
        RealSort::Int,
        ModelValidationLoop::Exceptional,
        2,
        StopReason::TimedOut,
    );
}
