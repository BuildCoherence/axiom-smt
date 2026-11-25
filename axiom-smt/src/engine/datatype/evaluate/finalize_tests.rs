//! The SAT finalizer seam: synthetic temporary assumptions and models, the veto of SAT and of the
//! model, and the corrected next check from rebuilt state.

use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::super::encode::prepare_solver;
use super::super::model::{build_with_control, FlatModel, ValueNode};
use super::super::{solve_str, solve_str_with_control, Input};
use super::{built, classify, finalize, Decision, Failure};
use crate::certify::dt_eval as e;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::sat::SolveResult;
use crate::query::{CancellationToken, CheckLimits};
use crate::term::Term;

/// `x` is `z` in every model.
const SOURCE: &str = "(set-logic QF_DT)
(declare-datatype N ((z) (s (p N))))
(declare-const x N)
(assert ((_ is z) x))
(assert (or ((_ is s) x) ((_ is z) x)))
(check-sat)
";

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// A SAT candidate of `SOURCE`, built from scratch: the input and its accepted model.
fn candidate() -> (Rc<Input>, FlatModel) {
    let control = Rc::new(live());
    let mut prepared = prepare_solver(SOURCE, control.clone(), usize::MAX).unwrap();
    assert_eq!(prepared.solver.solve(&[], &mut || false), SolveResult::Sat);
    let snapshot = prepared
        .solver
        .theory()
        .datatype()
        .model_snapshot()
        .unwrap();
    let model = build_with_control(&prepared.input, snapshot, &control, usize::MAX).unwrap();
    (prepared.input, model)
}

/// The captured formulas `((_ is z) x)`, true on every model, and `((_ is s) x)`, false on every
/// model.
fn formulas(input: &Input) -> (Term, Term) {
    let is_z = input.original_assertions[0];
    let is_s = input
        .context
        .term(input.original_assertions[1])
        .unwrap()
        .arguments()
        .find(|&argument| argument != is_z)
        .unwrap();
    (is_z, is_s)
}

fn rejection(decision: Result<Decision, String>) -> Option<String> {
    decision.err()
}

#[test]
fn a_false_assumption_vetoes_sat_and_its_model_then_a_corrected_check_succeeds() {
    let (input, model) = candidate();
    let (_, is_s) = formulas(&input);
    assert_eq!(
        rejection(finalize(&input, model, &[is_s], &live(), usize::MAX)).as_deref(),
        Some("model evaluation: FalseAssumption(0)")
    );
    let (input, model) = candidate();
    let (is_z, _) = formulas(&input);
    assert!(matches!(
        finalize(&input, model, &[is_z], &live(), usize::MAX),
        Ok(Decision::Sat(_))
    ));
}

#[test]
fn the_first_false_assumption_is_named_by_its_position() {
    let (input, model) = candidate();
    let (is_z, is_s) = formulas(&input);
    assert_eq!(
        rejection(finalize(
            &input,
            model,
            &[is_z, is_s, is_s],
            &live(),
            usize::MAX
        ))
        .as_deref(),
        Some("model evaluation: FalseAssumption(1)")
    );
}

#[test]
fn a_false_original_assertion_vetoes_before_any_assumption_then_a_corrected_check_succeeds() {
    let (input, mut model) = candidate();
    let (is_z, _) = formulas(&input);
    // The model's x becomes s(z): the first original assertion and the assumption are false.
    let x = model.constants[0];
    model.nodes.push(ValueNode::Datatype {
        instance: 0,
        constructor: 1,
        fields: vec![x.1],
    });
    model.constants[0].1 = model.nodes.len() - 1;
    model.term_values.insert(x.0, model.nodes.len() - 1);
    assert_eq!(
        rejection(finalize(&input, model, &[is_z], &live(), usize::MAX)).as_deref(),
        Some("model evaluation: FalseAssertion(0)")
    );
    let (input, model) = candidate();
    let (is_z, _) = formulas(&input);
    assert!(matches!(
        finalize(&input, model, &[is_z], &live(), usize::MAX),
        Ok(Decision::Sat(_))
    ));
}

#[test]
fn a_stopped_check_is_unknown_and_publishes_no_model() {
    let (input, model) = candidate();
    let (is_z, _) = formulas(&input);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(matches!(
        finalize(&input, model, &[is_z], &stopped, usize::MAX),
        Ok(Decision::Unknown(_))
    ));
}

#[test]
fn a_stop_or_a_spent_bound_is_unknown_and_every_other_outcome_is_invalid() {
    let mut declarations = e::DtDecls::new();
    let colors = declarations.sort(e::SortKind::Datatype);
    declarations.constructor(colors, &[]).unwrap();
    let control = live();
    let operation = e::TermBuilder::new(&declarations, &control)
        .bool(true)
        .unwrap();
    let unknown = [
        e::DtOutcome::Stopped(StopReason::Cancelled),
        e::DtOutcome::Incomplete(e::Incomplete {
            bound: e::Bound::Nodes,
            operation,
        }),
    ];
    for outcome in unknown {
        assert!(
            matches!(classify(outcome), Failure::Unknown(_)),
            "{outcome:?}"
        );
    }
    let invalid = [
        e::DtOutcome::FalseAssertion(0),
        e::DtOutcome::FalseAssumption(0),
        e::DtOutcome::Refused(e::Refusal::Foreign),
    ];
    for outcome in invalid {
        assert!(
            matches!(classify(outcome), Failure::Invalid(_)),
            "{outcome:?}"
        );
    }
    assert!(matches!(
        built(e::BuildError::Stopped(StopReason::TimedOut)),
        Failure::Unknown(_)
    ));
    assert!(matches!(
        built(e::BuildError::ValueLimit),
        Failure::Invalid(_)
    ));
}

#[test]
fn the_engine_answers_sat_only_on_an_evaluated_model_and_rebuilds_after_an_internal_error() {
    // Two value ids are fewer than the model needs: the evaluator's model builder refuses it.
    let refused = e::test_value_limit::with(2, || solve_str(SOURCE));
    assert!(refused.is_err(), "{refused:?}");
    let run = solve_str(SOURCE).unwrap();
    assert_eq!((run.status, run.model_evaluated), ("sat", true));
}

#[test]
fn a_spent_export_bound_is_unknown() {
    let (input, model) = candidate();
    let (is_z, _) = formulas(&input);
    assert!(matches!(
        finalize(&input, model, &[is_z], &live(), 1),
        Ok(Decision::Unknown(reason)) if reason == "evaluator export node bound"
    ));
}

/// A control whose clock passes its timeout from read `n` on; `reads` counts every clock read.
fn stopping_at(n: usize, reads: Rc<Cell<usize>>) -> CheckControl {
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        },
        move || {
            let seen = reads.get();
            reads.set(seen + 1);
            if seen >= n {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    )
}

#[test]
fn the_engine_answers_unknown_when_the_finalizer_stops() {
    let reads = Rc::new(Cell::new(0));
    let full = stopping_at(usize::MAX, reads.clone());
    let run = solve_str_with_control(SOURCE, Rc::new(full), usize::MAX).unwrap();
    assert_eq!(run.status, "sat");
    // The finalizer reads the clock last: a stop at one of the last reads lands in it.
    let total = reads.get();
    let mut stopped_in_finalizer = 0;
    for n in total.saturating_sub(64)..total {
        let control = stopping_at(n, Rc::new(Cell::new(0)));
        let Ok(run) = solve_str_with_control(SOURCE, Rc::new(control), usize::MAX) else {
            continue;
        };
        if run.status == "sat" {
            assert!(run.model_evaluated && run.reason.is_none(), "{n}: {run:?}");
        } else if run.reason.as_deref() == Some("TimedOut")
            || run
                .reason
                .as_deref()
                .is_some_and(|reason| reason.starts_with("model evaluation: Stopped"))
        {
            stopped_in_finalizer += 1;
        }
    }
    assert!(stopped_in_finalizer > 0, "no stop landed in the finalizer");
}
