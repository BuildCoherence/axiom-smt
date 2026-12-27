use super::*;
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn assignment(variables: usize, bits: usize) -> Vec<LBool> {
    (0..variables)
        .map(|i| LBool::from_bool(bits & (1 << i) != 0))
        .collect()
}

fn satisfies<'a>(clauses: impl Iterator<Item = &'a [Lit]>, model: &[LBool]) -> bool {
    clauses.into_iter().all(|clause| {
        clause
            .iter()
            .any(|&literal| value(model, literal) == Some(true))
    })
}

fn check_all_models(variables: usize, originals: &[Vec<Lit>], frozen: &[Var]) -> Plan {
    let control = control();
    let plan = plan(variables, originals, frozen, &control).unwrap();
    assert!(plan.steps.iter().all(|step| !frozen.contains(&step.pivot)));
    for bits in 0..1 << variables {
        let mut model = assignment(variables, bits);
        let original = satisfies(originals.iter().map(Vec::as_slice), &model);
        let reduced = satisfies(plan.live_clauses(), &model);
        assert!(!original || reduced, "original model lost: {originals:?}");
        if reduced {
            let saved = model.clone();
            assert!(
                plan.reconstruct(&mut model, &control).unwrap(),
                "{originals:?}"
            );
            assert!(satisfies(originals.iter().map(Vec::as_slice), &model));
            for &variable in frozen {
                assert_eq!(model[variable.index()], saved[variable.index()]);
            }
        }
    }
    plan
}

#[test]
fn bve_complete_signed_gates_preserve_frozen_models() {
    let [v, a, b, c, d] = [Var(0), Var(1), Var(2), Var(3), Var(4)];
    for output in [v.pos(), v.neg()] {
        let clauses = vec![
            vec![!output, a.neg()],
            vec![!output, b.pos()],
            vec![output, a.pos(), b.neg()],
            vec![output, c.pos()],
            vec![!output, d.neg()],
        ];
        let plan = check_all_models(5, &clauses, &[a, b, c, d]);
        assert_eq!(plan.steps.len(), 1);
        assert_eq!(plan.steps[0].gate.len(), 3);
        assert_eq!(plan.steps[0].added.len(), 3);
    }
}

#[test]
fn bve_frozen_variables_are_never_eliminated() {
    let v = Var(0);
    let clauses = vec![vec![v.pos()], vec![v.neg(), Var(1).pos()]];
    let plan = check_all_models(2, &clauses, &[v, Var(1)]);
    assert!(plan.steps.is_empty());
    assert_eq!(plan.live_clauses().count(), clauses.len());
}

#[test]
fn bve_reverse_extension_is_required_by_original_evaluation() {
    let v = Var(0);
    let clauses = vec![vec![v.pos()]];
    let plan = plan(1, &clauses, &[], &control()).unwrap();
    let mut model = vec![LBool::False];
    assert!(satisfies(plan.live_clauses(), &model));
    assert!(!plan.original_satisfied(&model, &control()).unwrap());
    assert!(plan.reconstruct(&mut model, &control()).unwrap());
    assert_eq!(model, vec![LBool::True]);
}

#[test]
fn bve_tautologies_and_empty_clauses_keep_their_meaning() {
    let v = Var(0);
    let clauses = vec![vec![v.pos(), v.neg()], vec![Var(1).neg()]];
    let plan = check_all_models(2, &clauses, &[]);
    assert!(!plan.live[0]);
    check_all_models(2, &[vec![], vec![v.pos()]], &[]);
}

#[test]
fn bve_unit_definition_handles_large_occurrence_lists_without_growth() {
    let v = Var(0);
    let mut clauses = vec![vec![v.pos()]];
    for variable in 1..150 {
        clauses.push(vec![v.neg(), Var(variable).pos()]);
    }
    let frozen: Vec<_> = (1..150).map(Var).collect();
    let plan = plan(150, &clauses, &frozen, &control()).unwrap();
    assert_eq!(plan.steps.len(), 1);
    assert_eq!(plan.steps[0].pivot, v);
    assert_eq!(plan.steps[0].gate.len(), 1);
    assert!(plan.live_clauses().all(|clause| clause.len() == 1));
    let mut model = vec![LBool::True; 150];
    model[0] = LBool::False;
    assert!(plan.reconstruct(&mut model, &control()).unwrap());
}

#[test]
fn bve_resource_stop_prevents_a_partial_plan() {
    let control = control();
    control.exhaust(ResourceKind::Memory).unwrap_err();
    assert_eq!(
        plan(1, &[vec![Var(0).pos()]], &[], &control).unwrap_err(),
        StopReason::ResourceExhausted(ResourceKind::Memory)
    );
}

#[test]
fn bve_eliminates_high_occurrence_pivots_and_skips_clause_growth() {
    let pivot = Var(0);
    for (positive, negative) in [(101, 1), (15, 15)] {
        let variables = positive + negative + 1;
        let mut clauses = Vec::new();
        for i in 1..variables {
            clauses.push(vec![pivot.lit(i > positive), Var(i as u32).pos()]);
        }
        let frozen: Vec<_> = (1..variables).map(|i| Var(i as u32)).collect();
        let control = control();
        let plan = plan(variables, &clauses, &frozen, &control).unwrap();
        assert_eq!(plan.steps.len(), usize::from(positive == 101));
        assert_eq!(
            plan.live_clauses().count(),
            if positive == 101 {
                positive
            } else {
                clauses.len()
            }
        );
        assert!(control.poll().is_ok());
    }
}

#[test]
fn bve_wide_resolution_is_skipped_before_scratch_allocation() {
    let mut positive = vec![Var(0).pos()];
    positive.extend((1..140).map(|i| Var(i).pos()));
    let clauses = vec![positive, vec![Var(0).neg(), Var(140).pos()]];
    let frozen: Vec<_> = (1..141).map(Var).collect();
    let control = control();
    let plan = plan(141, &clauses, &frozen, &control).unwrap();
    assert!(plan.steps.is_empty());
    assert!(control.poll().is_ok());
}

#[test]
fn bve_pair_costs_saturate_without_losing_candidates() {
    assert_eq!(priority(usize::MAX, 2, false), Some(usize::MAX));
    assert_eq!(priority(usize::MAX, 2, true), Some(0));
    assert_eq!(priority(0, 0, false), None);
    assert_eq!(priority(0, usize::MAX, false), Some(0));
}

#[test]
fn bve_counts_tautological_pairs_before_committing_a_pivot() {
    let pivot = Var(0);
    let shared = Var(1);
    let mut originals = Vec::new();
    for n in 0..150 {
        originals.push(vec![pivot.pos(), shared.pos(), Var(2 + n).pos()]);
        originals.push(vec![pivot.neg(), shared.neg(), Var(152 + n).pos()]);
    }
    let frozen: Vec<_> = (1..302).map(Var).collect();
    let control = control();
    let plan = plan(302, &originals, &frozen, &control).unwrap();
    assert!(plan.steps.is_empty());
    assert_eq!(plan.live_clauses().count(), originals.len());
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn bve_counts_duplicate_pairs_and_preserves_a_completed_prefix() {
    let [unit, pivot, a, b] = [Var(0), Var(1), Var(2), Var(3)];
    let mut originals = vec![vec![unit.pos()]];
    for _ in 0..150 {
        originals.push(vec![pivot.pos(), a.pos()]);
        originals.push(vec![pivot.neg(), b.pos()]);
    }
    let control = control();
    let plan = plan(4, &originals, &[a, b], &control).unwrap();
    assert_eq!(plan.steps.len(), 1);
    assert_eq!(plan.steps[0].pivot, unit);
    let mut model = vec![LBool::False, LBool::False, LBool::True, LBool::True];
    assert!(plan.reconstruct(&mut model, &control).unwrap());
    assert!(satisfies(originals.iter().map(Vec::as_slice), &model));
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn bve_gate_scans_stop_locally_before_any_mutation() {
    let pivot = Var(0);
    let mut clauses = vec![vec![pivot.pos(), Var(1).pos(), Var(2).pos()]; 3];
    clauses.extend(std::iter::repeat_n(
        vec![pivot.neg(), Var(3).pos(), Var(4).pos()],
        3,
    ));
    let control = control();
    for remaining in [0, 3, 9] {
        let mut effort = Effort { remaining };
        assert!(gate(
            &clauses,
            &[0, 1, 2],
            &[3, 4, 5],
            pivot,
            false,
            &control,
            &mut effort
        )
        .unwrap()
        .is_none());
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn bve_exhaustive_small_cnf_models_match_without_a_pass() {
    let mut seed = 0x3f84_d5b5_u32;
    for _ in 0..240 {
        let mut next = || {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            seed
        };
        let mut clauses = Vec::new();
        for _ in 0..next() % 10 {
            let mut clause = Vec::new();
            for _ in 0..next() % 5 {
                clause.push(Lit(next() % 8));
            }
            clauses.push(clause);
        }
        for frozen in [
            &[][..],
            &[Var(0), Var(2)][..],
            &[Var(0), Var(1), Var(2), Var(3)][..],
        ] {
            check_all_models(4, &clauses, frozen);
        }
    }
}

/// A gate-structured CNF built by a fixed recurrence: AND definitions of later variables over
/// earlier ones, then three-literal side clauses with repeats, units and tautologies.
fn gate_fixture(seed: u64, inputs: usize, gates: usize, sides: usize) -> Vec<Vec<Lit>> {
    let mut state = seed;
    let mut next = |bound: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize % bound
    };
    let literal = |variable: usize, negated: bool| Var(variable as u32).lit(negated);
    let mut clauses = Vec::new();
    for gate in 0..gates {
        let output = inputs + gate;
        let a = literal(next(output), next(2) == 0);
        let b = literal(next(output), next(2) == 0);
        clauses.push(vec![literal(output, true), a]);
        clauses.push(vec![literal(output, true), b]);
        clauses.push(vec![literal(output, false), !a, !b]);
    }
    let variables = inputs + gates;
    for side in 0..sides {
        match side % 11 {
            3 => clauses.push(clauses[next(clauses.len())].clone()),
            5 => clauses.push(vec![literal(next(variables), next(2) == 0)]),
            7 => {
                let variable = next(variables);
                clauses.push(vec![literal(variable, false), literal(variable, true)]);
            }
            _ => clauses.push(
                (0..3)
                    .map(|_| literal(next(variables), next(2) == 0))
                    .collect(),
            ),
        }
    }
    clauses
}

/// The planner's output on fixed fixtures, pinned as a digest of its full debug form, as the
/// planner that copied its originals and allocated per pivot produced it.
#[test]
fn bve_plans_match_their_recorded_digests() {
    use std::hash::{Hash, Hasher};
    let fixtures = [
        (1, 12, 40, 30, 0),
        (2, 30, 200, 120, 4),
        (3, 60, 600, 200, 16),
        (4, 8, 300, 600, 2),
        (5, 100, 1500, 50, 40),
    ];
    let mut digests = Vec::new();
    for (seed, inputs, gates, sides, frozen) in fixtures {
        let originals = gate_fixture(seed, inputs, gates, sides);
        let frozen: Vec<Var> = (0..frozen).map(|index| Var(index * 3)).collect();
        let plan = plan(inputs + gates, &originals, &frozen, &control()).unwrap();
        let text = format!("{plan:?}");
        let mut hasher = std::hash::DefaultHasher::new();
        text.hash(&mut hasher);
        digests.push((plan.steps.len(), text.len(), hasher.finish()));
    }
    assert_eq!(
        digests,
        [
            (52, 9193, 617634321249645026),
            (224, 46747, 6315352267339262101),
            (643, 136734, 2820503810345228420),
            (306, 95301, 12594969233521722880),
            (1439, 297870, 1002296014153610091),
        ]
    );
}
