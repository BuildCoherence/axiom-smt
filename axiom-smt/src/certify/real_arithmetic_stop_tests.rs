use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::tests::*;
use super::*;
use crate::certify::real_eval::{RealRoot, RealRoots};
use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;

/// A test-clock control whose Nth poll reports the timeout.
fn control_stopping_at(at: u64) -> Rc<CheckControl> {
    let count = Rc::new(Cell::new(0u64));
    let probe = count.clone();
    Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            probe.set(probe.get() + 1);
            if probe.get() >= at {
                Duration::from_secs(100)
            } else {
                Duration::ZERO
            }
        },
    ))
}

/// A test clock that never times out and records every poll, so a full run
/// pins the stage windows: removing or adding any poll changes the total.
fn counting_clock() -> (Rc<CheckControl>, Rc<Cell<u64>>) {
    let count = Rc::new(Cell::new(0u64));
    let probe = count.clone();
    (
        Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                ..CheckLimits::default()
            },
            move || {
                probe.set(probe.get() + 1);
                Duration::ZERO
            },
        )),
        count,
    )
}

fn stopped() -> RealArithmeticRefusal {
    RealArithmeticRefusal::Stopped(StopReason::TimedOut)
}

fn empty_roots() -> RealRoots {
    RealRoots {
        assertions: Box::new([]),
        assumptions: Box::new([]),
    }
}

// ---- constructor stages ----------------------------------------------------
// Every constructor loop polls before it mutates anything, and a failed
// construction produces no context at all, so a stop at any poll of a stage
// leaves nothing partial to observe.

fn census_context(
    control: Rc<CheckControl>,
) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    RealArithmeticContext::new(
        Vec::new(),
        empty_roots(),
        vec![0, 1, 2],
        control,
        usize::MAX,
    )
}

#[test]
fn census_stage_stops_leave_no_partial_state() {
    for at in [1u64, 2, 3] {
        assert!(matches!(
            census_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(census_context(control).is_ok());
    assert_eq!(count.get(), 3, "total polls for census");
}

fn node_form_context(
    control: Rc<CheckControl>,
) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
            node(RealNodeKind::Variable(2), RealSort::Real, &[]),
        ],
        empty_roots(),
        Vec::new(),
        control,
        usize::MAX,
    )
}

#[test]
fn node_form_stage_stops_leave_no_partial_state() {
    for at in [1u64, 2, 3] {
        assert!(matches!(
            node_form_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(node_form_context(control).is_ok());
    assert_eq!(count.get(), 3, "total polls for node form");
}

fn add_context(control: Rc<CheckControl>) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
            node(RealNodeKind::Add, RealSort::Real, &[0, 1, 0]),
        ],
        empty_roots(),
        vec![0, 1],
        control,
        usize::MAX,
    )
}

#[test]
fn read_form_add_stage_stops_leave_no_partial_state() {
    for at in [6u64, 7, 8] {
        assert!(matches!(
            add_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(add_context(control).is_ok());
    assert_eq!(count.get(), 8, "total polls for Add read_form");
}

fn sourced_context(
    control: Rc<CheckControl>,
) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    RealArithmeticContext::new_with_sources(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
            node(RealNodeKind::Add, RealSort::Real, &[0, 1, 0]),
            node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 2]),
            node(RealNodeKind::GreaterThan, RealSort::Boolean, &[1, 2]),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        ],
        RealRoots {
            assertions: vec![
                RealRoot {
                    node: 3,
                    position: 0,
                },
                RealRoot {
                    node: 4,
                    position: 1,
                },
                RealRoot {
                    node: 5,
                    position: 2,
                },
            ]
            .into_boxed_slice(),
            assumptions: Box::new([]),
        },
        vec![0, 1],
        vec![3, 4, 5],
        control,
        usize::MAX,
    )
}

#[test]
fn source_table_stage_stops_leave_no_partial_state() {
    for at in [12u64, 13, 14] {
        assert!(matches!(
            sourced_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(sourced_context(control).is_ok());
    assert_eq!(count.get(), 35, "total polls for sourced construction");
}

#[test]
fn root_position_stage_stops_leave_no_partial_state() {
    for at in [15u64, 16, 17] {
        assert!(matches!(
            sourced_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(sourced_context(control).is_ok());
    assert_eq!(count.get(), 35, "total polls for sourced construction");
}

#[test]
fn root_sort_stage_stops_leave_no_partial_state() {
    for at in [18u64, 19, 20] {
        assert!(matches!(
            sourced_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(sourced_context(control).is_ok());
    assert_eq!(count.get(), 35, "total polls for sourced construction");
}

#[test]
fn reachability_stage_stops_leave_no_partial_state() {
    // The source loop polls 12..14, root-position 15..17, root-sort 18..20;
    // the reachability sweep then pops 11 entries at 21..31.
    for at in [21u64, 26, 31] {
        assert!(matches!(
            sourced_context(control_stopping_at(at)),
            Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
        ));
    }
    let (control, count) = counting_clock();
    assert!(sourced_context(control).is_ok());
    assert_eq!(count.get(), 35, "total polls for sourced construction");
}

// ---- bind_atom ------------------------------------------------------------
// The held-entry scan polls before any entry is pushed, so a stop anywhere in
// the scan cannot leave a half-inserted binding.

fn binding_context(
    control: Rc<CheckControl>,
) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
            numeral("1"),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 2]),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 2]),
        ],
        RealRoots {
            assertions: vec![
                RealRoot {
                    node: 3,
                    position: 0,
                },
                RealRoot {
                    node: 4,
                    position: 1,
                },
            ]
            .into_boxed_slice(),
            assumptions: Box::new([]),
        },
        vec![0, 1],
        control,
        usize::MAX,
    )
}

fn four_binds(context: &mut RealArithmeticContext) -> Vec<Result<(), RealArithmeticRefusal>> {
    [
        context.bind_atom(RealSource::Original(3), lit(10, true)),
        context.bind_atom(RealSource::Original(4), lit(10, true)),
        context.bind_atom(
            RealSource::Split {
                origin: 3,
                relation: RealRelation::Equal,
            },
            lit(10, true),
        ),
        context.bind_atom(
            RealSource::Split {
                origin: 4,
                relation: RealRelation::Equal,
            },
            lit(10, true),
        ),
    ]
    .to_vec()
}

#[test]
fn bind_atom_held_stage_stops_leave_no_partial_state() {
    // Construction consumes 17 polls; bind index i then polls at
    // 18..=17+i, so a stop at 18, 19, 21 halts binds 1, 2, 3 respectively:
    // every earlier bind fully applied, the halted bind pushed nothing.
    for (at, halted) in [(18u64, 1usize), (19, 2), (21, 3)] {
        let mut context = binding_context(control_stopping_at(at)).unwrap();
        let binds = four_binds(&mut context);
        for (index, result) in binds.iter().enumerate() {
            if index < halted {
                assert_eq!(*result, Ok(()), "bind {index} at {at}");
            } else {
                assert_eq!(*result, Err(stopped()), "bind {index} at {at}");
            }
        }
    }
    let (control, count) = counting_clock();
    let mut twin = binding_context(control).unwrap();
    let binds = four_binds(&mut twin);
    assert_eq!(binds.into_iter().collect::<Vec<_>>(), vec![Ok(()); 4]);
    assert_eq!(count.get(), 23, "total polls for binding and four binds");
}

// ---- boolean gate steps ---------------------------------------------------
fn gate_context(control: Rc<CheckControl>) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    let context = RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Boolean, &[]),
            node(RealNodeKind::Variable(1), RealSort::Boolean, &[]),
            node(RealNodeKind::Variable(2), RealSort::Boolean, &[]),
            node(RealNodeKind::And, RealSort::Boolean, &[0, 1, 2]),
        ],
        roots(3),
        vec![0],
        control,
        usize::MAX,
    )?;
    let mut context = context;
    context.bind_boolean_atom(0, lit(5, true)).unwrap();
    context.bind_boolean_atom(1, lit(6, true)).unwrap();
    context.bind_boolean_atom(2, lit(7, true)).unwrap();
    Ok(context)
}

fn three_argument_gate() -> RealBooleanStep {
    RealBooleanStep::Gate {
        node: 3,
        output: lit(8, true),
        arguments: vec![lit(5, true), lit(6, true), lit(7, true)].into_boxed_slice(),
        clauses: vec![
            vec![lit(8, false), lit(5, true)].into_boxed_slice(),
            vec![lit(8, false), lit(6, true)].into_boxed_slice(),
            vec![lit(8, false), lit(7, true)].into_boxed_slice(),
            vec![lit(8, true), lit(5, false), lit(6, false), lit(7, false)].into_boxed_slice(),
        ]
        .into_boxed_slice(),
    }
}

#[test]
fn check_boolean_step_argument_stage_stops_leave_no_partial_state() {
    for at in [13u64, 14, 15] {
        let mut context = gate_context(control_stopping_at(at)).unwrap();
        assert_eq!(
            context.check_boolean_step(&three_argument_gate()),
            Err(stopped())
        );
    }
    let (control, count) = counting_clock();
    let mut twin = gate_context(control).unwrap();
    assert!(twin.check_boolean_step(&three_argument_gate()).is_ok());
    assert_eq!(
        count.get(),
        22,
        "total polls for gate construction and step"
    );
}

#[test]
fn check_boolean_step_alias_stage_stops_leave_no_partial_state() {
    for at in [16u64, 17, 18] {
        let mut context = gate_context(control_stopping_at(at)).unwrap();
        assert_eq!(
            context.check_boolean_step(&three_argument_gate()),
            Err(stopped())
        );
    }
    let (control, count) = counting_clock();
    let mut twin = gate_context(control).unwrap();
    assert!(twin.check_boolean_step(&three_argument_gate()).is_ok());
    assert_eq!(
        count.get(),
        22,
        "total polls for gate construction and step"
    );
}

#[test]
fn expected_gate_argument_stage_stops_leave_no_partial_state() {
    for at in [19u64, 21, 22] {
        let mut context = gate_context(control_stopping_at(at)).unwrap();
        assert_eq!(
            context.check_boolean_step(&three_argument_gate()),
            Err(stopped())
        );
    }
    let (control, count) = counting_clock();
    let mut twin = gate_context(control).unwrap();
    assert!(twin.check_boolean_step(&three_argument_gate()).is_ok());
    assert_eq!(
        count.get(),
        22,
        "total polls for gate construction and step"
    );
}

// ---- check_conflict index maps ---------------------------------------------
// check_conflict reads the context without mutating it, so a stop at any poll
// leaves the context exactly as the twin, which reaches the same Farkas
// refusal.

fn three_way_context(
    control: Rc<CheckControl>,
) -> Result<RealArithmeticContext, RealArithmeticRefusal> {
    let mut context = RealArithmeticContext::new_with_sources(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
            node(RealNodeKind::Variable(2), RealSort::Real, &[]),
            node(RealNodeKind::Add, RealSort::Real, &[0, 1]),
            node(RealNodeKind::Add, RealSort::Real, &[0, 2]),
            node(RealNodeKind::Add, RealSort::Real, &[1, 2]),
            numeral("0"),
            numeral("1"),
            node(RealNodeKind::LessEqual, RealSort::Boolean, &[3, 6]),
            node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[4, 7]),
            node(RealNodeKind::LessEqual, RealSort::Boolean, &[5, 6]),
        ],
        roots(8),
        vec![0, 1, 2],
        vec![8, 9, 10],
        control,
        usize::MAX,
    )?;
    context.bind_atom(RealSource::Original(8), lit(10, true))?;
    context.bind_atom(RealSource::Original(9), lit(11, true))?;
    context.bind_atom(RealSource::Original(10), lit(12, true))?;
    let recipes = [
        RealBoundRecipe {
            source: RealSource::Original(8),
            literal: lit(10, true),
            row: Some(3),
            bounds: vec![RealBound {
                tag: 1,
                source: RealSource::Original(8),
                literal: lit(10, true),
                variable: Some(3),
                terms: vec![(0, q("1")), (1, q("1"))].into_boxed_slice(),
                side: LraSide::Upper,
                value: q("0"),
                strict: false,
            }]
            .into_boxed_slice(),
        },
        RealBoundRecipe {
            source: RealSource::Original(9),
            literal: lit(11, true),
            row: Some(4),
            bounds: vec![RealBound {
                tag: 2,
                source: RealSource::Original(9),
                literal: lit(11, true),
                variable: Some(4),
                terms: vec![(0, q("1")), (2, q("1"))].into_boxed_slice(),
                side: LraSide::Lower,
                value: q("1"),
                strict: false,
            }]
            .into_boxed_slice(),
        },
        RealBoundRecipe {
            source: RealSource::Original(10),
            literal: lit(12, true),
            row: Some(5),
            bounds: vec![RealBound {
                tag: 3,
                source: RealSource::Original(10),
                literal: lit(12, true),
                variable: Some(5),
                terms: vec![(1, q("1")), (2, q("1"))].into_boxed_slice(),
                side: LraSide::Upper,
                value: q("0"),
                strict: false,
            }]
            .into_boxed_slice(),
        },
    ];
    for recipe in &recipes {
        context.check_bound_recipe(recipe)?;
    }
    Ok(context)
}

fn three_way_conflict() -> (RealArithmeticEvidence, Clause) {
    (
        RealArithmeticEvidence::Conflict {
            clause: clause(&[lit(10, false), lit(11, false), lit(12, false)]),
            rows: vec![
                RealRow {
                    slack: 3,
                    terms: vec![(0, q("1")), (1, q("1"))].into_boxed_slice(),
                },
                RealRow {
                    slack: 4,
                    terms: vec![(0, q("1")), (2, q("1"))].into_boxed_slice(),
                },
                RealRow {
                    slack: 5,
                    terms: vec![(1, q("1")), (2, q("1"))].into_boxed_slice(),
                },
            ]
            .into_boxed_slice(),
            bounds: vec![
                RealBound {
                    tag: 1,
                    source: RealSource::Original(8),
                    literal: lit(10, true),
                    variable: Some(3),
                    terms: vec![(0, q("1")), (1, q("1"))].into_boxed_slice(),
                    side: LraSide::Upper,
                    value: q("0"),
                    strict: false,
                },
                RealBound {
                    tag: 2,
                    source: RealSource::Original(9),
                    literal: lit(11, true),
                    variable: Some(4),
                    terms: vec![(0, q("1")), (2, q("1"))].into_boxed_slice(),
                    side: LraSide::Lower,
                    value: q("1"),
                    strict: false,
                },
                RealBound {
                    tag: 3,
                    source: RealSource::Original(10),
                    literal: lit(12, true),
                    variable: Some(5),
                    terms: vec![(1, q("1")), (2, q("1"))].into_boxed_slice(),
                    side: LraSide::Upper,
                    value: q("0"),
                    strict: false,
                },
            ]
            .into_boxed_slice(),
            premises: vec![
                RealPremise {
                    tag: 1,
                    multiplier: q("1"),
                },
                RealPremise {
                    tag: 2,
                    multiplier: q("1"),
                },
                RealPremise {
                    tag: 3,
                    multiplier: q("1"),
                },
            ]
            .into_boxed_slice(),
        },
        clause(&[lit(10, false), lit(11, false), lit(12, false)]),
    )
}

fn check_three_way(
    at: u64,
) -> Result<(RealArithmeticContext, RealArithmeticEvidence, Clause), RealArithmeticRefusal> {
    let context = three_way_context(control_stopping_at(at))?;
    let (evidence, clause) = three_way_conflict();
    Ok((context, evidence, clause))
}

fn assert_stage_stops(at: &[u64]) {
    for &threshold in at {
        let (context, evidence, clause) = check_three_way(threshold).unwrap();
        assert_eq!(context.check(&evidence, &clause), Err(stopped()));
    }
    let (control, count) = counting_clock();
    let context = three_way_context(control).unwrap();
    let (evidence, clause) = three_way_conflict();
    assert!(matches!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(_))
    ));
    assert_eq!(
        count.get(),
        94,
        "total polls for the three-way conflict check"
    );
}

#[test]
fn conflict_row_index_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[47, 48, 49]);
}

#[test]
fn conflict_bound_index_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[50, 51, 52]);
}

#[test]
fn conflict_premise_map_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[53, 54, 55]);
}

#[test]
fn conflict_checker_rows_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[56, 57, 58]);
}

#[test]
fn conflict_checker_bounds_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[59, 60, 61]);
}

#[test]
fn conflict_checker_premises_stage_stops_leave_no_partial_state() {
    assert_stage_stops(&[62, 63, 64]);
}
