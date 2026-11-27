#[test]
fn randomized_retained_memo_sequences_compare_every_successful_reuse() {
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(run_randomized_retained_memo_sequences)
        .unwrap()
        .join()
        .unwrap();
}

fn run_randomized_retained_memo_sequences() {
    let before = crate::engine::encode::retained_continuation::plan_observations_for_test();
    let mut refusals = 0;
    let mut stops = 0;
    let mut requests = 0;
    for seed in 1..=64u64 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let mut state = seed;
        let mut scoped = false;
        let mut commands = Vec::new();
        for index in 0..12 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let choice = state % 5;
            let predicate = if state & 8 == 0 { "p" } else { "(not p)" };
            let (segment, scope_change) = match (choice, scoped) {
                (0, false) => {
                    scoped = true;
                    (format!("(push 1)(assert {predicate})(check-sat)"), false)
                }
                (0, true) => {
                    scoped = false;
                    ("(pop 1)(check-sat)".to_owned(), true)
                }
                (1, true) => (
                    format!("(pop 1)(push 1)(assert {predicate})(check-sat)"),
                    true,
                ),
                (2, _) => ("(assert (or q (not q)))(check-sat)".to_owned(), false),
                _ => ("(check-sat)".to_owned(), false),
            };
            if index == 11 {
                commands.push(("(assert true)(assert true)(check-sat)".to_owned(), false));
            } else {
                commands.push((segment, scope_change));
            }
        }
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let retired = continue_checked(owner, fresh(&first, &control), &first, &control)
            .unwrap_or_else(|_| panic!("initial continuation refused"));
        let mut counts = (0, 0, 0);
        memo_sequence_steps(
            retired,
            &mut session,
            &control,
            &commands,
            seed,
            &mut counts,
        );
        requests += counts.0;
        refusals += counts.1;
        stops += counts.2;
    }
    let after = crate::engine::encode::retained_continuation::plan_observations_for_test();
    let computed = after.0 - before.0;
    let reused = after.1 - before.1;
    let compared = after.2 - before.2;
    let mismatches = after.3 - before.3;
    assert!(reused > 0);
    assert!(compared >= reused);
    assert_eq!(mismatches, 0);
    assert_eq!(requests, 768);
    assert_eq!(refusals, 16);
    assert_eq!(stops, 32);
    println!("randomized sequences=64 requests={requests} computed={computed} reuses={reused} comparisons={compared} mismatches={mismatches} refusals={refusals} stops={stops}");
}

fn memo_sequence_steps(
    retired: crate::engine::encode::retained_continuation::RetiredEngine<
        '_,
        crate::engine::sat::certificate::NoLrat,
    >,
    session: &mut crate::session::Session,
    control: &CheckControl,
    commands: &[(String, bool)],
    seed: u64,
    counters: &mut (usize, usize, usize),
) {
    use crate::engine::encode::retained_continuation::complete_scope_change;
    let (snapshot, _) = append_prepared(session, &commands[0].0);
    let last = commands.len() == 1;
    if last {
        reset_observation();
        let fault = match seed % 4 {
            1 => Some(Fault::Completion(9)),
            2 => Some(Fault::Completion(11)),
            3 => Some(Fault::Completion(29)),
            _ => None,
        };
        FAULT.with(|cell| *cell.borrow_mut() = fault);
    }
    let completed = if commands[0].1 {
        complete_scope_change(retired, &snapshot, control, &mut EngineStats::default()).map_err(
            |error| match error {
                crate::engine::encode::retained_continuation::PopFailure::Search(error) => {
                    format!("{error:?}")
                }
                crate::engine::encode::retained_continuation::PopFailure::Continuation(
                    crate::engine::encode::retained_continuation::ContinuationRefusal::Consumed(
                        error,
                    ),
                ) => format!("{error:?}"),
                crate::engine::encode::retained_continuation::PopFailure::Continuation(
                    crate::engine::encode::retained_continuation::ContinuationRefusal::Reusable {
                        reason,
                        ..
                    },
                ) => format!("{reason:?}"),
            },
        )
    } else {
        let next = continue_checked(
            retired.into_owner(),
            fresh(&snapshot, control),
            &snapshot,
            control,
        )
        .unwrap_or_else(|_| {
            panic!(
                "append continuation refused: seed {seed}, remaining {}",
                commands.len()
            )
        });
        complete_append(next, &snapshot, control, &mut EngineStats::default())
            .map_err(|error| format!("{error:?}"))
    };
    counters.0 += 1;
    if last && !seed.is_multiple_of(4) {
        FAULT.with(|cell| *cell.borrow_mut() = None);
        let error = completed.err().expect("the injected refusal must reject");
        let expected = if seed % 4 == 1 {
            "Readiness(Epoch)"
        } else {
            "Stopped(ResourceExhausted(Memory))"
        };
        assert!(error.contains(expected), "{error}");
        if seed % 4 == 1 {
            counters.1 += 1;
        } else {
            counters.2 += 1;
        }
        return;
    }
    let completed = completed.unwrap_or_else(|_| {
        panic!(
            "randomized continuation refused: seed {seed}, remaining {}",
            commands.len()
        )
    });
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("retained answer must be SAT");
    };
    retained_driver_model(&snapshot, candidate);
    let EngineAnswer::Sat(candidate) = solve(&snapshot, control, &mut EngineStats::default())
    else {
        panic!("fresh answer must be SAT");
    };
    retained_driver_model(&snapshot, candidate);
    if !last {
        memo_sequence_steps(
            completed.retired,
            session,
            control,
            &commands[1..],
            seed,
            counters,
        );
    }
}
