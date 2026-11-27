use std::cell::Cell;
use std::collections::hash_map::RandomState;
use std::rc::Rc;
use std::time::Duration;

use super::checker_tests::Env;
use super::refinement::{application_groups, forecast_pairs};
use super::*;
use crate::query::CheckLimits;

fn stopping_control(stop_at: usize) -> (CheckControl, Rc<Cell<usize>>) {
    let calls = Rc::new(Cell::new(0));
    let clock_calls = Rc::clone(&calls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            clock_calls.set(clock_calls.get() + 1);
            if clock_calls.get() >= stop_at {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    (control, calls)
}

fn reduced(env: &Env) -> Reduced {
    let declaration = match env.arena.view(env.applications[0]).unwrap().kind {
        IrKind::Ground(Operator::Apply(declaration)) => declaration,
        _ => panic!("application fixture"),
    };
    Reduced {
        mapping: env.mapping.clone(),
        map: env.mapping.iter().copied().collect(),
        roots: env.reduced_roots.clone(),
        applications: (0..2)
            .map(|index| AbstractApplication {
                source: env.applications[index],
                declaration,
                arguments: env.arguments[index].clone(),
                result: env.outputs[index],
            })
            .collect(),
        arrays: Default::default(),
        arithmetic: Vec::new(),
    }
}

fn partial(reduced: &Reduced) -> Refinement<'_> {
    Refinement {
        reduced,
        installed: HashSet::new(),
        lemmas: Vec::new(),
        eager: false,
        array_lemmas: Vec::new(),
        array_installed: HashSet::new(),
        arithmetic: arithmetic::State::default(),
    }
}

#[test]
fn checker_stop_is_one_outcome() {
    let env = Env::new(4, 1, false);
    let reduced = reduced(&env);
    let (control, calls) = stopping_control(2);
    control.poll().unwrap();
    let original = Original {
        roots: &env.roots,
        functions: &[],
        declarations: &env.declarations,
    };
    assert!(matches!(
        check_round(
            &env.context,
            &env.arena,
            &original,
            &partial(&reduced),
            &control,
            &Limits::default()
        ),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn compose_stop_is_one_outcome() {
    let mut env = Env::new(4, 1, false);
    let reduced = reduced(&env);
    let (control, calls) = stopping_control(2);
    control.poll().unwrap();
    assert!(matches!(
        compose_round(
            &mut env.arena,
            &partial(&reduced),
            &control,
            &Limits::default(),
            &mut Stats::default()
        ),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn compose_stops_at_each_poll_are_one_outcome() {
    let mut env = Env::new(4, 1, false);
    let initial_reduced = reduced(&env);
    let (control, calls) = stopping_control(usize::MAX);
    control.poll().unwrap();
    assert!(matches!(
        compose_round(
            &mut env.arena,
            &partial(&initial_reduced),
            &control,
            &Limits::default(),
            &mut Stats::default()
        )
        .unwrap(),
        BvOutcome::Satisfiable(_)
    ));
    let last_poll = calls.get();
    assert!(last_poll > 2);
    for stop_at in 2..=last_poll {
        let mut env = Env::new(4, 1, false);
        let reduced = reduced(&env);
        let (control, calls) = stopping_control(stop_at);
        control.poll().unwrap();
        let outcome = compose_round(
            &mut env.arena,
            &partial(&reduced),
            &control,
            &Limits::default(),
            &mut Stats::default(),
        );
        assert!(
            matches!(outcome, Err(Error::Stopped(StopReason::TimedOut))),
            "stop at {stop_at}, clock calls {}: {outcome:?}",
            calls.get()
        );
        assert_eq!(calls.get(), stop_at);
    }
}

#[test]
fn compose_error_stop_is_one_outcome() {
    use crate::check_control::ResourceKind;

    for reason in [
        StopReason::TimedOut,
        StopReason::Cancelled,
        StopReason::ResourceExhausted(ResourceKind::Steps),
        StopReason::ResourceExhausted(ResourceKind::Conflicts),
        StopReason::ResourceExhausted(ResourceKind::IdentityCapacity),
        StopReason::ResourceExhausted(ResourceKind::Memory),
    ] {
        for error in [
            ComposeError::Stopped(reason),
            ComposeError::Lower(crate::engine::aig::AigError::Stopped(reason)),
        ] {
            assert!(matches!(
                Error::from(error),
                Error::Stopped(actual) if actual == reason
            ));
        }
    }
    assert!(matches!(
        Error::from(ComposeError::IncompleteSolver),
        Error::Compose(ComposeError::IncompleteSolver)
    ));
}

#[test]
fn model_stop_is_one_outcome() {
    let (source, model, _) = super::tests::default_fixture();
    let (control, calls) = stopping_control(2);
    control.poll().unwrap();
    assert!(matches!(
        check_model(&source, &model, &control, &Limits::default()),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn lemma_install_stops_after_work_begins() {
    let mut env = Env::new(4, 1, false);
    let reduced = reduced(&env);
    let mut state = partial(&reduced);
    let (control, calls) = stopping_control(3);
    assert!(matches!(
        state.install(
            &env.context,
            &mut env.arena,
            &vec![(0, 1); 1025],
            &control,
            &Limits::default()
        ),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 3);
    assert_eq!(state.lemmas.len(), 1);
}

#[test]
fn application_grouping_stops_on_count() {
    let env = Env::new(4, 1, false);
    let reduced = reduced(&env);
    let (control, calls) = stopping_control(2);
    assert!(matches!(
        application_groups(
            &vec![reduced.applications[0].clone(); 1025],
            &control,
            RandomState::new()
        ),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn pair_forecast_stops_on_count() {
    let (control, calls) = stopping_control(2);
    assert!(matches!(
        forecast_pairs(&vec![vec![0, 1]; 1025], &control),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn eager_lemma_sequences_are_stable_across_fresh_maps() {
    let mut env = Env::new(4, 1, false);
    let mut reduced = reduced(&env);
    let sort = env.arena.view(env.outputs[0]).unwrap().sort;
    let other = env.context.declare("other", &[sort], sort).unwrap();
    let extra: Vec<_> = (0..2)
        .map(|index| {
            let output = env
                .context
                .declare(format!("extra_{index}"), &[], sort)
                .unwrap();
            AbstractApplication {
                source: env
                    .arena
                    .intern_application(other, &[sort], sort, &env.arguments[index])
                    .unwrap(),
                declaration: other,
                arguments: env.arguments[index].clone(),
                result: env
                    .arena
                    .intern_application(output, &[], sort, &[])
                    .unwrap(),
            }
        })
        .collect();
    reduced.applications.insert(1, extra[0].clone());
    reduced.applications.push(extra[1].clone());
    let control = CheckControl::new(&CheckLimits::default());
    let expected = vec![
        congruence(&env.context, &mut env.arena, &reduced, 0, 2, &control).unwrap(),
        congruence(&env.context, &mut env.arena, &reduced, 1, 3, &control).unwrap(),
    ];
    let control = CheckControl::new(&CheckLimits::default());
    for _ in 0..32 {
        assert_eq!(
            application_groups(&reduced.applications, &control, RandomState::new()).unwrap(),
            vec![vec![0, 2], vec![1, 3]]
        );
        let state = Refinement::new(
            &env.context,
            &mut env.arena,
            &reduced,
            &control,
            &Limits::default(),
            &mut Stats::default(),
        )
        .unwrap();
        assert_eq!(state.lemmas, expected);
    }
}

#[test]
fn checker_node_bound_is_sixteen_per_source_node_per_round() {
    let limits = Limits {
        nodes: 37,
        lemmas: 11,
        rounds: 2,
        ..Limits::default()
    };
    assert_eq!(
        checker_budget(&limits).unwrap(),
        CheckBudget {
            nodes: 592,
            pairs: 11
        }
    );
    assert_eq!(
        checker_budget(&limits).unwrap(),
        CheckBudget {
            nodes: 592,
            pairs: 11
        }
    );
    fn error_trait<E: std::error::Error>() {}
    error_trait::<Error>();
}

#[test]
fn the_public_route_checks_every_round_without_a_fixed_bound() {
    assert_eq!(
        checker_budget(&Limits::public()).unwrap(),
        CheckBudget::unbounded()
    );
}

#[test]
fn the_public_route_installs_lemmas_past_the_internal_default() {
    let mut env = Env::new(1, 1, false);
    let reduced = reduced(&env);
    let control = CheckControl::new(&CheckLimits::default());
    let lazy = Limits {
        seed_pairs: 0,
        ..Limits::public()
    };
    let mut state = Refinement::new(
        &env.context,
        &mut env.arena,
        &reduced,
        &control,
        &lazy,
        &mut Stats::default(),
    )
    .unwrap();
    state.lemmas = vec![env.roots[0]; Limits::default().lemmas];
    assert_eq!(
        state
            .install(&env.context, &mut env.arena, &[(0, 1)], &control, &lazy)
            .unwrap(),
        1
    );
}

#[test]
fn congruence_instantiation_stops_within_long_argument_list() {
    let mut env = Env::new(1, 1025, false);
    let reduced = reduced(&env);
    let (control, calls) = stopping_control(2);
    assert!(matches!(
        congruence(&env.context, &mut env.arena, &reduced, 0, 1, &control),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}
