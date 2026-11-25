use super::super::file_driver::{read_events, PreparedEvent};
use super::super::model::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

fn events(source: &str, logic: RealSyntaxLogic) -> Vec<String> {
    let control = CheckControl::new(&CheckLimits::default());
    let mut sequence = Vec::new();
    let result = read_events(
        &mut source.as_bytes(),
        "input.smt2",
        logic,
        &control,
        usize::MAX,
        |event, _, defs| {
            match event {
                PreparedEvent::Definition { id } => {
                    assert!(id < defs.graph.definitions.len());
                    sequence.push(format!("definition:{id}"));
                }
                PreparedEvent::Assertion { ordinal, graph } => {
                    assert_eq!(graph.nodes[graph.root].sort(), RealSyntaxSort::Boolean);
                    sequence.push(format!("assertion:{ordinal}"));
                }
                PreparedEvent::CheckSat { assertions } => {
                    sequence.push(format!("check:{assertions}"))
                }
                PreparedEvent::Metadata => {}
            }
            Ok::<_, std::convert::Infallible>(())
        },
    );
    assert!(result.result.is_ok());
    sequence
}

#[test]
fn integer_event_order_and_prepared_definition_identity() {
    let source =
        "(set-logic QF_LIA)(define-fun n () Int 3)(assert (= n 3))(assert true)(check-sat)";
    assert_eq!(
        events(source, RealSyntaxLogic::QfLia),
        vec!["definition:0", "assertion:0", "assertion:1", "check:2"]
    );
}

#[test]
fn real_event_order_and_prepared_definition_identity() {
    let source =
        "(set-logic QF_LRA)(define-fun n () Real 3)(assert (= n 3))(assert true)(check-sat)";
    assert_eq!(
        events(source, RealSyntaxLogic::QfLra),
        vec!["definition:0", "assertion:0", "assertion:1", "check:2"]
    );
}

#[test]
fn event_reader_logic_matches_the_supplied_real_profile() {
    let source="(set-logic QF_UFLRA)(declare-sort U 0)(declare-fun f (Real) Real)(assert (= (f 1) 2))(check-sat)";
    assert_eq!(
        events(source, RealSyntaxLogic::QfUflra),
        vec!["assertion:0", "check:1"]
    );
}

#[test]
fn event_check_sat_keeps_exact_prefix_occurrences() {
    let source = "(set-logic QF_LIA)(assert true)(check-sat)(assert false)";
    assert_eq!(
        events(source, RealSyntaxLogic::QfLia),
        vec!["assertion:0", "check:1", "assertion:1"]
    );
}

#[test]
fn event_consumer_refusal_is_not_a_reader_refusal() {
    let control = CheckControl::new(&CheckLimits::default());
    let source = "(set-logic QF_LIA)(assert true)(check-sat)";
    let result = read_events(
        &mut source.as_bytes(),
        "input.smt2",
        RealSyntaxLogic::QfLia,
        &control,
        usize::MAX,
        |event, _, _| {
            if matches!(event, PreparedEvent::Assertion { .. }) {
                Err("consumer")
            } else {
                Ok(())
            }
        },
    );
    assert!(matches!(
        result.result,
        Err(super::super::file_driver::FileFailure::Consumer("consumer"))
    ));
}

#[test]
fn event_driver_preserves_wrong_sort_and_multiple_query_refusals() {
    let control = CheckControl::new(&CheckLimits::default());
    for source in [
        "(set-logic QF_LIA)(assert 1)",
        "(set-logic QF_LRA)(check-sat)(check-sat)",
    ] {
        let logic = if source.contains("QF_LIA") {
            RealSyntaxLogic::QfLia
        } else {
            RealSyntaxLogic::QfLra
        };
        let result = read_events(
            &mut source.as_bytes(),
            "input.smt2",
            logic,
            &control,
            usize::MAX,
            |_, _, _| Ok::<_, std::convert::Infallible>(()),
        );
        assert!(matches!(
            result.result,
            Err(super::super::file_driver::FileFailure::Preparation(
                RealSyntaxOutcome::Error(_)
            ))
        ));
    }
}
