use super::checker_tests::Env;
use super::*;
use crate::query::CheckLimits;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

pub(crate) fn clock(stop_at: usize) -> (CheckControl, Rc<Cell<usize>>) {
    let calls = Rc::new(Cell::new(0));
    let observed = Rc::clone(&calls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            observed.set(observed.get() + 1);
            if observed.get() >= stop_at {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    (control, calls)
}

#[test]
fn freeze_walk_and_atom_visits_are_counted() {
    let mut env = Env::new(4, 1, false);
    let (control, calls) = clock(usize::MAX);
    let problem = env
        .arena
        .freeze_bv_problem_controlled(&env.reduced_roots, || {
            control.poll().map_err(Error::Stopped)
        })
        .unwrap();
    assert_eq!(calls.get(), 17);
    assert_eq!(problem.nodes().len(), 3);
    assert_eq!(problem.widths().len(), 1);
    assert_eq!(problem.atoms().len(), 1);
    let order: Vec<_> = problem.nodes().iter().map(|node| node.id).collect();
    assert_eq!(
        order,
        vec![env.outputs[0], env.outputs[1], env.reduced_roots[0]]
    );
}

#[test]
fn compose_round_counts_freeze_work_before_compilation() {
    let mut env = Env::new(4, 1, false);
    let plain = env.arena.freeze_bv_problem(&env.reduced_roots).unwrap();
    let limits = Limits::default();
    let (control, baseline) = clock(usize::MAX);
    let (expected, _) = decide_preprocessed_certified_with_limits(
        &plain,
        &limits.aig,
        &ComposeLimits::for_budget(&limits.aig),
        &control,
    )
    .unwrap();
    let expected: BvOutcome = expected.into();
    let reduced = Reduced {
        mapping: Vec::new(),
        map: HashMap::new(),
        roots: env.reduced_roots.clone(),
        applications: Vec::new(),
        arrays: Default::default(),
        arithmetic: Vec::new(),
    };
    let state = Refinement {
        reduced: &reduced,
        installed: HashSet::new(),
        lemmas: Vec::new(),
        eager: false,
        array_lemmas: Vec::new(),
        array_installed: HashSet::new(),
        arithmetic: arithmetic::State::default(),
    };
    let (control, calls) = clock(usize::MAX);
    let actual = compose_round(
        &mut env.arena,
        &state,
        &control,
        &limits,
        &mut Stats::default(),
    )
    .unwrap();
    assert_eq!(actual, expected);
    assert_eq!(calls.get(), baseline.get() + 1);
}

#[test]
fn counted_poll_interval_and_first_iteration_are_fixed() {
    let (control, calls) = clock(2);
    refinement::poll_count(&control, 0).unwrap();
    for count in 1..1024 {
        refinement::poll_count(&control, count).unwrap();
    }
    assert_eq!(calls.get(), 1);
    assert!(matches!(
        refinement::poll_count(&control, 1024),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn freeze_walk_stops_inside_traversal() {
    let mut env = Env::new(4, 1, false);
    let (control, calls) = clock(6);
    let result = env
        .arena
        .freeze_bv_problem_controlled(&env.reduced_roots, || {
            control.poll().map_err(Error::Stopped)
        });
    assert!(matches!(result, Err(Error::Stopped(StopReason::TimedOut))));
    assert_eq!(calls.get(), 6);
}

#[test]
fn freeze_atom_loop_stops_before_publication() {
    let mut env = Env::new(4, 1, false);
    let (control, calls) = clock(17);
    let result = env
        .arena
        .freeze_bv_problem_controlled(&env.reduced_roots, || {
            control.poll().map_err(Error::Stopped)
        });
    assert!(matches!(result, Err(Error::Stopped(StopReason::TimedOut))));
    assert_eq!(calls.get(), 17);
}

#[test]
fn decoded_bits_stop_between_bits_and_keep_the_high_bit() {
    use crate::engine::bv_compose::DecodedNode;
    let env = Env::new(4, 1, false);
    let width = uf::POLL_INTERVAL + 1;
    let mut bits = vec![false; width];
    bits[width - 1] = true;
    let candidate = Candidate {
        nodes: vec![DecodedNode {
            source: env.outputs[0],
            width: Some(u32::try_from(width).unwrap()),
            bits,
        }],
    };
    let (control, calls) = clock(3);
    assert!(matches!(
        decoded(&candidate, &control),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(calls.get(), 3);
    let (control, calls) = clock(usize::MAX);
    let values = decoded(&candidate, &control).unwrap();
    assert_eq!(calls.get(), 3);
    let Value::Word(Word::Wide { value, .. }) = &values[&env.outputs[0]] else {
        panic!("wide word candidate")
    };
    assert!(value.get_bit(u32::try_from(width - 1).unwrap()));
}

#[test]
fn abstract_override_walk_adds_its_own_counted_polls() {
    let env = Env::new(4, 1, false);
    let plain = CheckControl::new(&CheckLimits::default());
    let source = Source::new(
        &env.context,
        &env.arena,
        &env.roots,
        &[env.declarations[2]],
        &plain,
        usize::MAX,
    )
    .unwrap();
    let reduced = Reduced {
        mapping: env.mapping.clone(),
        map: env.mapping.iter().copied().collect(),
        roots: env.reduced_roots.clone(),
        applications: Vec::new(),
        arrays: Default::default(),
        arithmetic: Vec::new(),
    };
    let values = HashMap::new();
    let overrides: Vec<_> = source
        .query
        .nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            (matches!(node, UfNode::Apply { .. }) || source.variable_positions.contains(&index))
                .then(|| model::zero(node.sort()).unwrap())
        })
        .collect();
    let (reference, reference_calls) = clock(usize::MAX);
    let expected = uf::abstract_values(&source.query, &overrides, &reference, usize::MAX).unwrap();
    let (control, calls) = clock(usize::MAX);
    assert_eq!(
        abstract_values(&source, &reduced, &values, &control, usize::MAX).unwrap(),
        expected
    );
    assert_eq!(calls.get(), reference_calls.get() + 1);
}

fn rows_source() -> Source {
    use crate::certify::bv_eval::uf::{UfQuery, UfSignature};
    use crate::certify::bv_eval::{BvNode, BvSort};
    let word = BvSort::BitVec { width: 4 };
    let constant = |bits| UfNode::Bv(BvNode::constant(4, &Word::try_from_u64(4, bits).unwrap()));
    Source {
        arrays: Vec::new(),
        originals: Vec::new(),
        positions: HashMap::new(),
        variables: HashSet::new(),
        variable_positions: HashSet::new(),
        functions: Vec::new(),
        query: UfQuery {
            nodes: vec![
                constant(2),
                constant(1),
                UfNode::Apply {
                    function: 0,
                    sort: word,
                    args: vec![0],
                },
                UfNode::Apply {
                    function: 0,
                    sort: word,
                    args: vec![1],
                },
                UfNode::Apply {
                    function: 0,
                    sort: word,
                    args: vec![0],
                },
            ],
            assertions: Vec::new(),
            assumptions: Vec::new(),
            signatures: vec![UfSignature {
                name: "f".into(),
                arguments: vec![word],
                result: word,
            }],
        },
    }
}

#[test]
fn lift_rows_keep_first_occurrence_and_poll_each_input_loop() {
    let source = rows_source();
    let word = |bits| Value::Word(Word::try_from_u64(4, bits).unwrap());
    let values = [word(2), word(1), word(3), word(4), word(3)];
    for _ in 0..32 {
        let (control, calls) = clock(usize::MAX);
        let model = lift(&source, &values, &control).unwrap();
        assert_eq!(calls.get(), 10);
        assert_eq!(
            model.functions[0].rows,
            vec![
                UfRow {
                    arguments: vec![word(2)],
                    result: word(3)
                },
                UfRow {
                    arguments: vec![word(1)],
                    result: word(4)
                },
            ]
        );
    }
    for stop_at in [9, 10] {
        let (control, calls) = clock(stop_at);
        assert!(matches!(
            lift(&source, &values, &control),
            Err(Error::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), stop_at);
    }
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        lift(
            &source,
            &[word(2), word(1), word(3), word(4), word(5)],
            &control
        ),
        Err(Error::ConflictingTable(0))
    ));
    let model = lift(
        &source,
        &[word(2), word(1), word(0), word(4), word(0)],
        &control,
    )
    .unwrap();
    assert_eq!(
        model.functions[0].rows,
        vec![UfRow {
            arguments: vec![word(1)],
            result: word(4)
        }]
    );
}

#[test]
fn controlled_freeze_preserves_bv_refusals_and_direct_stops() {
    let mut env = Env::new(4, 1, false);
    let actual = env.arena.view(env.outputs[0]).unwrap().sort;
    let (control, calls) = clock(usize::MAX);
    let result = env
        .arena
        .freeze_bv_problem_controlled(&[env.outputs[0]], || control.poll().map_err(Error::Stopped));
    assert!(
        matches!(result, Err(Error::Bv(BvError::Ir(IrError::SortMismatch { expected, actual: found }))) if expected == env.context.bool_sort() && found == actual)
    );
    assert_eq!(calls.get(), 1);
    let (control, calls) = clock(1);
    let result = env
        .arena
        .freeze_bv_problem_controlled(&[env.outputs[0]], || control.poll().map_err(Error::Stopped));
    assert!(matches!(result, Err(Error::Stopped(StopReason::TimedOut))));
    assert_eq!(calls.get(), 1);
}
