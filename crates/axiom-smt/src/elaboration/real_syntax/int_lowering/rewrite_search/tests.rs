use super::*;
use crate::elaboration::real_syntax::RealSyntaxLogic;
use crate::query::{CancellationToken, CheckLimits};

fn fixture(body: &str) -> (pipe::Prepared, Parsed, Bound, Rc<CheckControl>) {
    let source = super::super::tests::script(body);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let prepared = pipe::prepare(
        &mut source.as_bytes(),
        "owned-fixture",
        RealSyntaxLogic::QfLia,
        &mut meter,
    )
    .unwrap();
    let problem = super::super::backend::problem(&prepared.lowered, &mut meter).unwrap();
    let (parsed, binding) = pipe::bound(
        source.as_bytes(),
        RealSyntaxLogic::QfLia,
        &prepared.originals,
        &prepared.lowered,
        &problem,
        &control,
    )
    .unwrap();
    (prepared, parsed, binding, control)
}

#[test]
fn optional_preparation_preserves_memory_stops_with_a_shorter_deadline() {
    let parent = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(100)),
        ..CheckLimits::default()
    }));
    let optional = RewriteBudget::control(&parent);
    assert!(!Rc::ptr_eq(&parent, &optional));
    assert_eq!(
        optional.exhaust(crate::check_control::ResourceKind::Memory),
        Err(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        ))
    );
    assert_eq!(parent.poll(), Ok(()));
    assert!(matches!(
        fallback_within(&parent, &optional),
        Attempt::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        ))
    ));
    assert_eq!(
        parent.poll(),
        Err(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        ))
    );
}

#[test]
fn an_optional_preparation_timeout_leaves_the_original_control_live() {
    let elapsed = Rc::new(Cell::new(std::time::Duration::ZERO));
    let clock = elapsed.clone();
    let parent = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    ));
    let optional = RewriteBudget::control(&parent);
    elapsed.set(std::time::Duration::from_millis(500));
    assert_eq!(optional.poll(), Err(StopReason::TimedOut));
    assert!(matches!(
        fallback_within(&parent, &optional),
        Attempt::Fallback
    ));
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn optional_preparation_cannot_hide_cancellation() {
    let token = CancellationToken::new();
    let parent = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(100)),
        cancellation: Some(token.clone()),
    }));
    let optional = RewriteBudget::control(&parent);
    token.cancel();
    assert_eq!(optional.poll(), Err(StopReason::Cancelled));
    assert!(matches!(
        fallback_within(&parent, &optional),
        Attempt::Stopped(StopReason::Cancelled)
    ));
    assert_eq!(parent.poll(), Err(StopReason::Cancelled));
}

#[test]
fn preparation_yields_before_spending_the_enclosing_work_allowance() {
    for timeout in [None, Some(std::time::Duration::from_secs(4))] {
        let (prepared, parsed, binding, _) = fixture("(assert (= (ite b 1 2) 1))");
        let parent = CheckControl::with_test_clock(
            &CheckLimits {
                timeout,
                ..CheckLimits::default()
            },
            || std::time::Duration::ZERO,
        );
        let control = Rc::new(parent.within_work(32));
        let mut original_calls = 0;
        let outcome = race_eligible(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new(),
            1,
            |child| {
                original_calls += 1;
                assert!(!Rc::ptr_eq(&child, &control));
                assert_eq!(child.poll(), Ok(()));
                JoinRun {
                    answer: JoinAnswer::CheckedSat { values: Vec::new() },
                    raw: crate::engine::sat::SolveResult::Sat,
                    costs: [0; 4],
                    budget: None,
                }
            },
        );
        assert_eq!(original_calls, 1);
        assert!(matches!(outcome, Attempt::Original(_)));
        assert_eq!(control.poll(), Ok(()));
    }
}

fn preparation_poll_count(originals: &Originals, parsed: &Parsed, bits: usize) -> usize {
    const WORK: usize = 1 << 16;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(WORK));
    let budget = RewriteBudget::with_control(originals, control.clone(), bits).unwrap();
    assert!(prepare(originals, parsed, &budget).unwrap().is_some());
    let remaining = (0..WORK).take_while(|_| control.poll().is_ok()).count();
    WORK - remaining
}

#[test]
fn completed_preparation_survives_later_slices_and_its_optional_deadline() {
    for (body, unsat) in [
        ("(assert (= (ite b 1 2) 1))", false),
        ("(assert (= (ite b 1 2) 9))", true),
    ] {
        let (prepared, parsed, binding, _) = fixture(body);
        let limits = Limits::corpus();
        let initial_work = preparation_poll_count(&prepared.originals, &parsed, limits.bits) + 1;
        let elapsed = Rc::new(Cell::new(std::time::Duration::ZERO));
        let clock = elapsed.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(4)),
                ..CheckLimits::default()
            },
            move || clock.get(),
        ));
        let mut original_calls = 0;
        let outcome = race_eligible_stages(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            limits,
            &RewriteSession::new(),
            initial_work,
            1,
            |_| {
                original_calls += 1;
                elapsed.set(std::time::Duration::from_secs(2));
                JoinRun {
                    answer: JoinAnswer::Incomplete {
                        detail: "original pivot limit".into(),
                    },
                    raw: crate::engine::sat::SolveResult::Unknown,
                    costs: [0; 4],
                    budget: None,
                }
            },
        );
        assert_eq!(original_calls, 1);
        if unsat {
            assert!(matches!(outcome, Attempt::Unsat));
        } else {
            assert!(matches!(outcome, Attempt::Sat { .. }));
        }
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn unfinished_preparation_keeps_its_original_optional_deadline() {
    let (prepared, parsed, binding, _) = fixture("(assert (= (ite b 1 2) 9))");
    let elapsed = Rc::new(Cell::new(std::time::Duration::ZERO));
    let clock = elapsed.clone();
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(4)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    ));
    let outcome = race_eligible(
        &prepared.originals,
        &parsed,
        &binding,
        &control,
        Limits::corpus(),
        &RewriteSession::new(),
        1,
        |_| {
            elapsed.set(std::time::Duration::from_secs(2));
            JoinRun {
                answer: JoinAnswer::Incomplete {
                    detail: "original pivot limit".into(),
                },
                raw: crate::engine::sat::SolveResult::Unknown,
                costs: [2, 3, 5, 7],
                budget: None,
            }
        },
    );
    let Attempt::Original(original) = outcome else {
        panic!("unfinished preparation outlived its deadline");
    };
    assert_eq!(original.costs, [2, 3, 5, 7]);
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn cancellation_during_sliced_preparation_preserves_the_parent_stop() {
    let (prepared, parsed, binding, _) = fixture("(assert (= (ite b 1 2) 1))");
    let token = CancellationToken::new();
    let cancel = token.clone();
    let reads = Rc::new(Cell::new(0));
    let calls = reads.clone();
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(100)),
            cancellation: Some(token),
        },
        move || {
            calls.set(calls.get() + 1);
            if calls.get() == 4 {
                cancel.cancel();
            }
            std::time::Duration::ZERO
        },
    ));
    let outcome = race_eligible(
        &prepared.originals,
        &parsed,
        &binding,
        &control,
        Limits::corpus(),
        &RewriteSession::new(),
        schedule::INITIAL_WORK,
        |_| panic!("cancelled preparation reached the original search"),
    );
    assert!(matches!(outcome, Attempt::Stopped(StopReason::Cancelled)));
    assert_eq!(control.poll(), Err(StopReason::Cancelled));
}

#[test]
fn independently_bound_search_view_preserves_current_roots_and_models() {
    for body in [
        "(assert (= (ite b 1 2) 1))",
        "(assert (= (ite b 1 1) 1))(assert (= x (- 3)))",
        "(assert (= (ite b 1 2) (ite c 2 3)))",
    ] {
        let (prepared, parsed, binding, control) = fixture(body);
        let outcome = attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new(),
        );
        assert!(matches!(outcome, Attempt::Sat { .. }));
    }
}

#[test]
fn candidate_collection_preserves_current_nodes_roots_and_symbol_identity() {
    for body in [
        "(assert (= (ite b 1 2) 1))",
        "(assert (= (ite b (ite c 1 2) 3) 1))",
        "(define-fun pick ((n Int)) Int (ite b n 2)) (assert (= (pick 1) (pick 3)))",
    ] {
        let (prepared, _, _, control) = fixture(body);
        let original = &prepared.originals;
        let before = format!(
            "{:?}{:?}{:?}{:?}",
            original.nodes,
            original
                .roots
                .iter()
                .map(|r| (r.node, r.position))
                .collect::<Vec<_>>(),
            original.symbols,
            original.symbol_ids
        );
        let candidates = detector::candidates(original, &control).unwrap();
        assert!(!candidates.is_empty());
        assert!(detector::eligible(original, &candidates, &control).unwrap());
        let after = format!(
            "{:?}{:?}{:?}{:?}",
            original.nodes,
            original
                .roots
                .iter()
                .map(|r| (r.node, r.position))
                .collect::<Vec<_>>(),
            original.symbols,
            original.symbol_ids
        );
        assert_eq!(before, after);
    }
}

#[test]
fn an_observed_work_cap_cannot_publish_a_rewritten_refutation() {
    let (prepared, parsed, _, control) =
        fixture("(assert (= (ite b 1 2) 1))(assert (= (ite b 1 2) 2))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    assert!(view.problem.variables > 0);
    let child = Rc::new(control.within_work(0));
    assert!(child.poll().is_err());
    let run =
        integer_join::check_integer_default(&view.problem, child.clone(), usize::MAX, usize::MAX);
    assert!(matches!(run.answer, JoinAnswer::Stopped(_)));
    assert!(!matches!(
        checked_candidate(&view, &child, run.answer),
        Candidate::Unsat
    ));
    #[cfg(feature = "certify")]
    {
        let child = Rc::new(control.within_work(0));
        assert!(child.poll().is_err());
        let run = integer_join::check_integer_full(
            &view.problem,
            child.clone(),
            usize::MAX,
            usize::MAX,
            view.binding.token.clone(),
        );
        assert!(matches!(run.answer, JoinAnswer::Stopped(_)));
        assert!(!matches!(
            checked_candidate(&view, &child, run.answer),
            Candidate::Unsat
        ));
    }
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn missing_projection_symbols_receive_sort_defaults_but_bad_values_fall_back() {
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 1))(assert (= x 0))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let mut view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    view.lowered.integer_symbols.clear();
    view.lowered.boolean_symbols.clear();
    let mut meter = budget.meter();
    let projected = model(&prepared.originals, &view, &[], &mut meter).unwrap();
    assert_eq!(
        projected.symbol_values.len(),
        prepared.originals.symbols.len()
    );
    for (symbol, value) in projected.symbols.iter().zip(projected.values.iter()) {
        match (symbol.result_sort, value) {
            (RealSort::Int, RealEvalValue::Int(value)) => assert_eq!(value, &0),
            (RealSort::Boolean, RealEvalValue::Boolean(value)) => assert!(!value),
            _ => panic!("sort default"),
        }
    }
    let integer = prepared
        .originals
        .symbols
        .iter()
        .position(|symbol| symbol.result_sort == RealSort::Int)
        .unwrap();
    view.lowered
        .integer_symbols
        .insert(u32::try_from(integer).unwrap(), u32::MAX);
    assert!(model(&prepared.originals, &view, &[], &mut meter).is_err());
    assert!(model(
        &prepared.originals,
        &view,
        &[ExactRational::new(ExactInteger::from(1), ExactInteger::from(2)).unwrap()],
        &mut meter
    )
    .is_err());
}

#[test]
fn original_judge_rejects_a_forged_rewritten_projection() {
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let mut view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    view.lowered.boolean_symbols.clear();
    let projected = model(&prepared.originals, &view, &[], &mut budget.meter()).unwrap();
    assert!(
        pipe::validate_candidate(&prepared.originals, &projected, Limits::corpus(), &control)
            .is_err()
    );
    assert!(pipe::judged(&binding, &parsed, projected).is_err());
}

#[test]
fn bound_source_judge_rejection_disables_the_rewrite_session() {
    let (prepared, parsed, current_binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    let (_, _, opposite_binding, _) = fixture("(assert (= (ite b 1 2) 2))");
    let session = Rc::new(RewriteSession::new());
    let observer = session.clone();
    assert!(!session.disabled());
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &current_binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &opposite_binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Fallback
    ));
    assert!(session.disabled());
    assert!(observer.disabled());
}

#[test]
fn quoted_definitions_and_parameters_produce_an_originally_judged_model() {
    let (prepared, parsed, binding, control) = fixture(
        "(define-fun |pick value| ((|argument value| Int)) Int (ite |b| |argument value| 2))\
         (assert (! (= (|pick value| 1) 1) :named |finite assertion|))",
    );
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new(),
        ),
        Attempt::Sat { .. }
    ));
}

#[test]
fn rewrite_optional_stop_does_not_publish_partial_view() {
    let (prepared, parsed, binding, _) = fixture("(assert (= (ite b 1 2) 1))");
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    }));
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new()
        ),
        Attempt::Stopped(_)
    ));
}

#[cfg(feature = "certify")]
#[test]
fn certify_rewritten_refutation_requires_full_checked_receipt() {
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 9))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    assert!(matches!(
        find_candidate(&view, &budget, Limits::corpus(), &RewriteSession::new()),
        Candidate::Unsat
    ));
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new()
        ),
        Attempt::Unsat
    ));
}

#[cfg(feature = "certify")]
#[test]
fn default_sat_probe_finishes_without_full_search() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let result = probe_then_full(
        &control,
        |_| Candidate::Model(vec![super::super::q(3)]),
        |_| panic!("a completed SAT probe needs no refutation search"),
    );
    assert!(matches!(result, Candidate::Model(values) if values == vec![super::super::q(3)]));
    assert!(control.poll().is_ok());
}

#[cfg(feature = "certify")]
#[test]
fn default_unsat_needs_the_full_bound_receipt() {
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 9))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    let result = probe_then_full(
        &control,
        |child| {
            let run = integer_join::check_integer_default(
                &view.problem,
                child.clone(),
                usize::MAX,
                usize::MAX,
            );
            assert!(matches!(run.answer, JoinAnswer::DefaultUnsat));
            let candidate = checked_candidate(&view, &child, run.answer);
            assert!(matches!(candidate, Candidate::NoModel));
            candidate
        },
        |child| {
            let run = integer_join::check_integer_full(
                &view.problem,
                child.clone(),
                usize::MAX,
                usize::MAX,
                view.binding.token.clone(),
            );
            checked_candidate(&view, &child, run.answer)
        },
    );
    assert!(matches!(result, Candidate::Unsat));
}

#[cfg(feature = "certify")]
#[test]
fn terminal_sat_probe_refusal_leaves_full_search_runnable() {
    for returns_model in [false, true] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let full_calls = Cell::new(0);
        let result = probe_then_full(
            &control,
            |child| {
                assert!(Rc::ptr_eq(&child, &control));
                Candidate::NoModel
            },
            |child| {
                assert!(Rc::ptr_eq(&child, &control));
                assert!(child.poll().is_ok());
                full_calls.set(full_calls.get() + 1);
                if returns_model {
                    Candidate::Model(Vec::new())
                } else {
                    Candidate::Unsat
                }
            },
        );
        if returns_model {
            assert!(matches!(result, Candidate::Model(_)));
        } else {
            assert!(matches!(result, Candidate::Unsat));
        }
        assert_eq!(full_calls.get(), 1);
        assert!(control.poll().is_ok());
    }
}

#[cfg(feature = "certify")]
#[test]
fn an_exhausted_sat_probe_yields_to_the_original_before_a_later_slice() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let probe_calls = Cell::new(0);
    let original_calls = Cell::new(0);
    let result = schedule::race_with_slice(
        &control,
        |child| {
            let candidate = probe_then_full(
                &child,
                |probe_control| {
                    assert!(Rc::ptr_eq(&child, &probe_control));
                    probe_calls.set(probe_calls.get() + 1);
                    if probe_calls.get() == 1 {
                        while probe_control.poll().is_ok() {}
                        Candidate::Stopped
                    } else {
                        Candidate::Model(Vec::new())
                    }
                },
                |_| panic!("a model or local stop needs no Full search"),
            );
            match candidate {
                model @ Candidate::Model(_) => schedule::Slice::Complete(model),
                _ => schedule::Slice::Refused,
            }
        },
        |child| {
            original_calls.set(original_calls.get() + 1);
            while child.poll().is_ok() {}
            schedule::Slice::<()>::Refused
        },
        8,
    );
    assert!(matches!(
        result,
        Ok(schedule::Winner::Rewritten(Candidate::Model(_)))
    ));
    assert_eq!(probe_calls.get(), 2);
    assert_eq!(original_calls.get(), 1);
    assert!(control.poll().is_ok());
}

#[cfg(feature = "certify")]
#[test]
fn only_models_from_the_sat_probe_can_decide_the_rewritten_problem() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let result = probe_then_full(&control, |_| Candidate::Unsat, |_| Candidate::NoModel);
    assert!(matches!(result, Candidate::NoModel));
}

#[cfg(feature = "certify")]
#[test]
fn a_stopped_native_probe_never_starts_full_search() {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let result = probe_then_full(
        &control,
        |_| Candidate::Stopped,
        |_| panic!("a stopped native probe must yield to the outer race"),
    );
    assert!(matches!(result, Candidate::Stopped));
    assert!(control.poll().is_ok());
}

#[cfg(feature = "certify")]
#[test]
fn full_search_uses_the_same_remaining_rewritten_slice() {
    let parent = Rc::new(CheckControl::new(&CheckLimits::default()));
    let control = Rc::new(parent.within_work(12));
    let result = probe_then_full(
        &control,
        |child| {
            assert!(Rc::ptr_eq(&child, &control));
            for _ in 0..6 {
                child.poll().unwrap();
            }
            Candidate::NoModel
        },
        |child| {
            assert!(Rc::ptr_eq(&child, &control));
            let completed = (0..7).take_while(|_| child.poll().is_ok()).count();
            assert!(completed < 7);
            Candidate::Unsat
        },
    );
    assert!(matches!(result, Candidate::Stopped));
    assert!(control.work_stopped());
    assert!(parent.poll().is_ok());
}

#[cfg(feature = "certify")]
#[test]
fn terminal_full_refusals_remain_nondecisive() {
    for stopped in [false, true] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let result = probe_then_full(
            &control,
            |_| Candidate::NoModel,
            |_| {
                if stopped {
                    Candidate::Stopped
                } else {
                    Candidate::NoModel
                }
            },
        );
        assert!(matches!(
            (stopped, result),
            (true, Candidate::Stopped) | (false, Candidate::NoModel)
        ));
    }
}

#[cfg(feature = "certify")]
#[test]
fn parent_cancellation_vetoes_both_candidate_searches() {
    for stop_at in 0..3 {
        let token = CancellationToken::new();
        let control = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        }));
        if stop_at == 0 {
            token.cancel();
        }
        let result = probe_then_full(
            &control,
            |_| {
                assert_ne!(stop_at, 0);
                if stop_at == 1 {
                    token.cancel();
                    Candidate::Model(Vec::new())
                } else {
                    Candidate::NoModel
                }
            },
            |_| {
                assert_eq!(stop_at, 2);
                token.cancel();
                Candidate::Unsat
            },
        );
        assert!(matches!(result, Candidate::Stopped));
        assert_eq!(control.poll(), Err(StopReason::Cancelled));
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn default_unsat_requires_the_bound_rewritten_view() {
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 9))");
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new()
        ),
        Attempt::Unsat
    ));
}

#[test]
fn finite_integer_equality_eliminates_arithmetic_branch_variables() {
    let (original, parsed, _, control) = fixture("(assert (= (ite b 1 2) 9))");
    assert!(original.lowered.input.integer_variables > 0);
    let budget = RewriteBudget::new(&original.originals, &control, 1_048_576).unwrap();
    let view = prepare(&original.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    assert_eq!(view.lowered.input.integer_variables, 0);
}

#[test]
fn printed_rewrite_miter_roundtrips_and_refutes_the_root_difference() {
    let (prepared, _, _, control) = fixture("(assert (= (ite b (- 3) 2) (- 3)))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let rewritten = finite_ite::rewrite(&prepared.originals, &mut budget.meter())
        .unwrap()
        .unwrap();
    let directory = std::env::temp_dir().join(format!(
        "axiom-integer-ite-miter-test-{}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).unwrap();
    dump::write(
        &prepared.originals,
        &rewritten.originals,
        &directory,
        &control,
    )
    .unwrap();
    let text = std::fs::read_to_string(directory.join("root-miter.smt2")).unwrap();
    std::fs::remove_dir_all(&directory).unwrap();
    let row = pipe::run(
        &mut text.as_bytes(),
        "printed-root-miter",
        RealSyntaxLogic::QfLia,
        control,
        Limits::corpus(),
    );
    assert_eq!(row.outcome, Outcome::Unsat);
}

#[test]
fn checked_rewrite_cannot_bind_another_source_problem() {
    let (prepared, _, _, control) = fixture("(assert (= (ite b 1 2) 1))");
    let (_, other, _, _) = fixture("(assert (= (ite b 1 2) 2))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let mut meter = budget.meter();
    let proposal = finite_ite::rewrite(&prepared.originals, &mut meter)
        .unwrap()
        .unwrap();
    let checked = finite_ite::check(&prepared.originals, proposal, &mut meter).unwrap();
    assert!(bind_checked(&other, checked, &budget, &mut meter).is_err());
}

#[test]
fn a_strengthened_root_cannot_publish_unsat() {
    use crate::certify::real_eval::{RealNode, RealNodeKind as K, RealRoot};
    use crate::certify::real_rewrite::{Mapping, Rewritten};

    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 1))");
    let original = &prepared.originals;
    let mut arena = original.nodes.clone();
    let false_id = u32::try_from(arena.len()).unwrap();
    arena.push(RealNode {
        kind: K::BoolLiteral(false),
        sort: RealSort::Boolean,
        args: Box::new([]),
        constant: None,
    });
    let mut mapped: Vec<_> = (0..original.nodes.len())
        .map(|id| Mapping {
            raw: u32::try_from(id).unwrap(),
            result: u32::try_from(id).unwrap(),
        })
        .collect();
    mapped[original.roots[0].node as usize].result = false_id;
    let mut output = Originals::new();
    output.symbols = original.symbols.clone();
    output.symbol_ids = original.symbol_ids.clone();
    let mut output_sources = Vec::new();
    for (id, node) in arena.iter().enumerate() {
        if matches!(node.kind, K::Variable(_) | K::BoolLiteral(false)) {
            output_sources.push(u32::try_from(id).unwrap());
            output.nodes.push(node.clone());
        }
    }
    output.roots.push(RealRoot {
        node: u32::try_from(output.nodes.len() - 1).unwrap(),
        position: 0,
    });
    let proposal = Rewritten {
        originals: output,
        arena,
        steps: Vec::new(),
        mapped,
        output_sources,
    };
    let budget = RewriteBudget::new(original, &control, 1_048_576).unwrap();
    let mut meter = budget.meter();
    let answer = match finite_ite::check(original, proposal, &mut meter) {
        Ok(checked) => {
            let view = bind_checked(&parsed, checked, &budget, &mut meter).unwrap();
            match find_candidate(&view, &budget, Limits::corpus(), &RewriteSession::new()) {
                Candidate::Unsat => publish_unsat(&control),
                _ => Attempt::Fallback,
            }
        }
        Err(_) => Attempt::Fallback,
    };
    assert!(!matches!(answer, Attempt::Unsat));
}

#[cfg(feature = "certify")]
#[test]
fn a_foreign_full_receipt_cannot_publish_rewritten_unsat() {
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 9))");
    let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
    let mut view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    let run = integer_join::check_integer_full(
        &view.problem,
        control.clone(),
        usize::MAX,
        usize::MAX,
        view.binding.token.clone(),
    );
    assert!(matches!(run.answer, JoinAnswer::FullUnsat { .. }));
    view.binding.token = Rc::new(());
    let candidate = checked_candidate(&view, &control, run.answer);
    assert!(!matches!(candidate, Candidate::Unsat));
}

#[cfg(feature = "certify")]
#[test]
fn a_full_receipt_cannot_publish_for_another_rewritten_problem() {
    for equivalent in [false, true] {
        let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 9))");
        let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
        let mut view = prepare(&prepared.originals, &parsed, &budget)
            .unwrap()
            .unwrap();
        let run = integer_join::check_integer_full(
            &view.binding.problem,
            control.clone(),
            usize::MAX,
            usize::MAX,
            view.binding.token.clone(),
        );
        assert!(matches!(run.answer, JoinAnswer::FullUnsat { .. }));
        let mut other = Problem {
            identity: view.problem.identity.clone(),
            group: view.problem.group.clone(),
            variables: view.problem.variables,
            atoms: view.problem.atoms.clone(),
            nodes: view.problem.nodes.clone(),
            assertions: view.problem.assertions.clone(),
            expected: view.problem.expected,
        };
        if !equivalent {
            other.assertions.clear();
        }
        view.problem = Rc::new(other);
        assert!(!matches!(
            checked_candidate(&view, &control, run.answer),
            Candidate::Unsat
        ));
    }
}

#[test]
fn cancellation_after_refutation_vetoes_unsat_publication() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert!(matches!(
        publish_unsat(&control),
        Attempt::Stopped(StopReason::Cancelled)
    ));
}

#[test]
fn rejected_or_incomplete_rewritten_search_runs_the_original() {
    for failed in [
        JoinAnswer::Defect("rejected certificate".into()),
        JoinAnswer::Incomplete {
            detail: "unfinished refutation".into(),
        },
    ] {
        let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 1))");
        let budget = RewriteBudget::new(&prepared.originals, &control, 1_048_576).unwrap();
        let view = prepare(&prepared.originals, &parsed, &budget)
            .unwrap()
            .unwrap();
        let mut failed = Some(failed);
        let mut original_calls = 0;
        let winner = schedule::race(
            &control,
            |child| {
                assert!(matches!(
                    checked_candidate(&view, &child, failed.take().unwrap()),
                    Candidate::NoModel
                ));
                schedule::Slice::<Attempt>::Refused
            },
            |child| {
                original_calls += 1;
                assert!(Rc::ptr_eq(&child, &control));
                let mut meter = Meter {
                    control: &child,
                    used: 0,
                    bound: usize::MAX,
                    bits: 1_048_576,
                };
                let problem =
                    super::super::backend::problem(&prepared.lowered, &mut meter).unwrap();
                schedule::Slice::Complete(integer_join::check_integer(
                    &problem,
                    child,
                    usize::MAX,
                    usize::MAX,
                ))
            },
        )
        .unwrap();
        assert_eq!(original_calls, 1);
        assert!(matches!(
            winner,
            schedule::Winner::Original(JoinRun {
                answer: JoinAnswer::CheckedSat { .. },
                ..
            })
        ));
    }
}

#[test]
fn original_incomplete_does_not_hide_a_later_checked_rewritten_answer() {
    for (body, unsat) in [
        ("(assert (= (ite b 1 2) 1))", false),
        ("(assert (= (ite b 1 2) 9))", true),
    ] {
        let (prepared, parsed, binding, control) = fixture(body);
        assert!(eligible(&prepared.originals, &control));
        let mut original_calls = 0;
        let outcome = race_eligible(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new(),
            1,
            |child| {
                original_calls += 1;
                assert!(!Rc::ptr_eq(&child, &control));
                assert!(!child.work_exhausted());
                JoinRun {
                    answer: JoinAnswer::Incomplete {
                        detail: "original pivot limit".into(),
                    },
                    raw: crate::engine::sat::SolveResult::Unknown,
                    costs: [3, 5, 7, 11],
                    budget: Some(integer_join::JoinBudget::Pivots(13)),
                }
            },
        );
        assert_eq!(original_calls, 1);
        if unsat {
            assert!(matches!(outcome, Attempt::Unsat));
        } else {
            assert!(matches!(outcome, Attempt::Sat { .. }));
        }
    }
}

#[test]
fn both_terminal_refusals_preserve_the_original_run_metadata() {
    for initial_work in [1, schedule::INITIAL_WORK] {
        let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
        assert!(eligible(&prepared.originals, &control));
        let mut limits = Limits::corpus();
        limits.work = 0;
        let mut original_calls = 0;
        let outcome = race_eligible(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            limits,
            &RewriteSession::new(),
            initial_work,
            |child| {
                original_calls += 1;
                assert_eq!(Rc::ptr_eq(&child, &control), initial_work != 1);
                JoinRun {
                    answer: JoinAnswer::Incomplete {
                        detail: "original branch limit".into(),
                    },
                    raw: crate::engine::sat::SolveResult::Unknown,
                    costs: [3, 5, 7, 11],
                    budget: Some(integer_join::JoinBudget::Branches(13)),
                }
            },
        );
        assert_eq!(original_calls, 1);
        let Attempt::Original(run) = outcome else {
            panic!("original fallback was not preserved");
        };
        assert_eq!(run.raw, crate::engine::sat::SolveResult::Unknown);
        assert_eq!(run.costs, [3, 5, 7, 11]);
        assert_eq!(run.budget, Some(integer_join::JoinBudget::Branches(13)));
        assert!(matches!(
            run.answer,
            JoinAnswer::Incomplete { detail } if detail == "original branch limit"
        ));
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn cancellation_overrides_a_retained_original_run() {
    let (prepared, parsed, binding, _) = fixture("(assert (= (ite b 1 2) 1))");
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let mut original_calls = 0;
    let outcome = race_eligible(
        &prepared.originals,
        &parsed,
        &binding,
        &control,
        Limits::corpus(),
        &RewriteSession::new(),
        1,
        |_| {
            original_calls += 1;
            token.cancel();
            JoinRun {
                answer: JoinAnswer::Incomplete {
                    detail: "original pivot limit".into(),
                },
                raw: crate::engine::sat::SolveResult::Unknown,
                costs: [3, 5, 7, 11],
                budget: Some(integer_join::JoinBudget::Pivots(13)),
            }
        },
    );
    assert_eq!(original_calls, 1);
    assert!(matches!(outcome, Attempt::Stopped(StopReason::Cancelled)));
}

#[test]
fn decisive_original_answers_finish_before_the_surviving_rewritten_search() {
    for answer in [
        JoinAnswer::CheckedSat { values: Vec::new() },
        JoinAnswer::DefaultSat { values: Vec::new() },
        JoinAnswer::CheckedUnsat,
        JoinAnswer::DefaultUnsat,
    ] {
        let unsat = matches!(&answer, JoinAnswer::CheckedUnsat | JoinAnswer::DefaultUnsat);
        let body = if unsat {
            "(assert (= (ite b 1 2) 9))"
        } else {
            "(assert (= (ite b 1 2) 1))"
        };
        let (prepared, parsed, binding, control) = fixture(body);
        let expected_kind = std::mem::discriminant(&answer);
        let mut answer = Some(answer);
        let mut original_calls = 0;
        let outcome = race_eligible(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &RewriteSession::new(),
            1,
            |_| {
                original_calls += 1;
                JoinRun {
                    answer: answer.take().unwrap(),
                    raw: if unsat {
                        crate::engine::sat::SolveResult::Unsat
                    } else {
                        crate::engine::sat::SolveResult::Sat
                    },
                    costs: [3, 5, 7, 11],
                    budget: None,
                }
            },
        );
        assert_eq!(original_calls, 1);
        let Attempt::Original(run) = outcome else {
            panic!("decisive original answer was not preserved");
        };
        assert_eq!(std::mem::discriminant(&run.answer), expected_kind);
        assert_eq!(run.costs, [3, 5, 7, 11]);
        assert_eq!(run.budget, None);
    }
}

#[test]
fn native_model_survives_a_fresh_work_slice_without_repeating_search() {
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 1))");
    let limits = Limits::corpus();
    let budget = RewriteBudget::new(&prepared.originals, &control, limits.bits).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    let first = native_candidate(&view, &control, limits, &RewriteSession::new());
    let Candidate::Model(first) = first else {
        panic!("native model")
    };
    let child = Rc::new(control.within_work(first.len() + 1));
    let second = native_candidate(&view, &child, limits, &RewriteSession::new());
    assert!(matches!(second, Candidate::Model(values) if values == first));
    assert!(!child.work_stopped());
    let stopped = Rc::new(control.within_work(0));
    assert!(matches!(
        native_candidate(&view, &stopped, limits, &RewriteSession::new()),
        Candidate::Stopped
    ));
}

#[test]
fn incremental_rewritten_queries_reuse_preparation_and_judge_current_originals() {
    let session = RewriteSession::new();
    session.enable_preparation();
    assert!(session.preparation.borrow().is_none());
    let mut epoch = None;
    for (value, expected) in [(1, true), (2, false), (1, true)] {
        let (prepared, parsed, binding, control) =
            fixture(&format!("(assert (= (ite b 1 2) {value}))"));
        let Attempt::Sat { model, .. } = attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &session,
        ) else {
            panic!("rewritten query did not produce a checked model");
        };
        let symbol = model
            .symbols
            .iter()
            .position(|symbol| symbol.name == "b")
            .unwrap();
        let value = model.symbol_values[symbol].unwrap() as usize;
        assert_eq!(model.values[value], RealEvalValue::Boolean(expected));
        let current = session
            .preparation
            .borrow()
            .as_ref()
            .unwrap()
            .epoch_for_test();
        assert!(current.is_some());
        match epoch {
            None => epoch = current,
            Some(_) => assert_eq!(current, epoch),
        }
    }
}

#[test]
fn standalone_rewritten_queries_do_not_retain_preparation() {
    let session = RewriteSession::new();
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert!(session.preparation.borrow().is_none());
}

#[test]
fn clearing_rewritten_preparation_returns_the_session_to_cold_queries() {
    let session = RewriteSession::new();
    session.enable_preparation();
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert!(session.preparation_epoch_for_test().is_some());
    session.clear_preparation();
    assert!(!session.disabled());
    assert!(!session.preparation_enabled.get());
    assert!(session.preparation_epoch_for_test().is_none());
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert!(session.preparation_epoch_for_test().is_none());
}

#[test]
fn rejection_of_current_source_clears_rewritten_preparation() {
    let session = RewriteSession::new();
    session.enable_preparation();
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert!(session.preparation.borrow().is_some());
    let (_, _, opposite_binding, _) = fixture("(assert (= (ite b 1 2) 2))");
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &opposite_binding,
            &control,
            Limits::corpus(),
            &session,
        ),
        Attempt::Fallback
    ));
    assert!(session.disabled());
    assert!(session.preparation.borrow().is_none());
    session.enable_preparation();
    assert!(!session.preparation_enabled.get());
}

#[test]
fn rewritten_local_stop_keeps_preparation_with_the_search_until_completion() {
    let session = RewriteSession::new();
    session.enable_preparation();
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 1))");
    let limits = Limits::corpus();
    let budget = RewriteBudget::new(&prepared.originals, &control, limits.bits).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    let child = Rc::new(control.within_work(1));
    assert!(matches!(
        native_candidate(&view, &child, limits, &session),
        Candidate::Stopped
    ));
    assert!(child.work_stopped());
    assert!(view.native.borrow().search.is_some());
    assert!(session.preparation.borrow().is_none());
    assert!(matches!(
        native_candidate(&view, &control, limits, &session),
        Candidate::Model(_)
    ));
    assert!(view.native.borrow().search.is_none());
    assert!(session
        .preparation
        .borrow()
        .as_ref()
        .unwrap()
        .epoch_for_test()
        .is_some());
}

#[test]
fn abandoning_a_rewritten_search_discards_its_pending_preparation() {
    let session = RewriteSession::new();
    session.enable_preparation();
    let (prepared, parsed, binding, control) = fixture("(assert (= (ite b 1 2) 1))");
    let limits = Limits::corpus();
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            limits,
            &session,
        ),
        Attempt::Sat { .. }
    ));
    let epoch = session.preparation_epoch_for_test().unwrap();
    let budget = RewriteBudget::new(&prepared.originals, &control, limits.bits).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    let child = Rc::new(control.within_work(1));
    assert!(matches!(
        native_candidate(&view, &child, limits, &session),
        Candidate::Stopped
    ));
    assert!(view.native.borrow().search.is_some());
    drop(view);
    assert!(session.preparation.borrow().is_none());
    assert!(matches!(
        attempt(
            &prepared.originals,
            &parsed,
            &binding,
            &control,
            limits,
            &session,
        ),
        Attempt::Sat { .. }
    ));
    assert_ne!(session.preparation_epoch_for_test(), Some(epoch));
}

#[test]
fn cached_native_refutation_retains_its_builds_authority() {
    let (prepared, parsed, _, control) = fixture("(assert (= (ite b 1 2) 9))");
    let limits = Limits::corpus();
    let budget = RewriteBudget::new(&prepared.originals, &control, limits.bits).unwrap();
    let view = prepare(&prepared.originals, &parsed, &budget)
        .unwrap()
        .unwrap();
    for child in [control.clone(), Rc::new(control.within_work(1))] {
        let candidate = native_candidate(&view, &child, limits, &RewriteSession::new());
        #[cfg(feature = "certify")]
        assert!(matches!(candidate, Candidate::NoModel));
        #[cfg(not(feature = "certify"))]
        assert!(matches!(candidate, Candidate::Unsat));
    }
    #[cfg(feature = "certify")]
    assert!(matches!(
        find_candidate(&view, &budget, limits, &RewriteSession::new()),
        Candidate::Unsat
    ));
}

#[test]
fn copying_a_cached_model_charges_each_value_and_preserves_the_model() {
    let parent = Rc::new(CheckControl::new(&CheckLimits::default()));
    let candidate = Candidate::Model(vec![super::super::q(1), super::super::q(2)]);
    let child = parent.within_work(1);
    assert!(matches!(
        copy_candidate(&candidate, &child),
        Candidate::Stopped
    ));
    assert!(child.work_stopped());
    assert!(
        matches!(copy_candidate(&candidate, &parent), Candidate::Model(values)
        if values == vec![super::super::q(1), super::super::q(2)])
    );
}

#[test]
fn a_cached_model_copy_refuses_failed_reservation() {
    let control = CheckControl::new(&CheckLimits::default());
    let candidate = Candidate::Model(vec![super::super::q(1)]);
    let copied = crate::check_control::test_allocations::refusing_allocations_from(1, || {
        copy_candidate(&candidate, &control)
    });
    assert!(matches!(copied, Candidate::NoModel));
    assert_eq!(control.poll(), Ok(()));
}
