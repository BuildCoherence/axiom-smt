use super::*;

#[test]
fn cumulative_slots_admit_roots_below_the_legacy_memory_allowance() {
    let mut f = Fixture::new(1, 0);
    let root = f
        .arena
        .intern_ground(Operator::BoolConst(true), f.boolean, &[])
        .unwrap();
    let mut b = budget();
    b.max_vars = 1;
    b.max_work = 100;
    let problem = f.arena.freeze_bv_problem(&[root; 114]).unwrap();
    assert_eq!(resources::preflight(&problem, &b, &control()), Ok(804));
    assert!(compile_bv(&problem, &b, &control()).is_ok());
}

#[test]
fn cumulative_slots_admit_roots_above_the_legacy_memory_allowance() {
    let mut f = Fixture::new(1, 0);
    let root = f
        .arena
        .intern_ground(Operator::BoolConst(true), f.boolean, &[])
        .unwrap();
    let mut b = budget();
    b.max_vars = 1;
    b.max_work = 100;
    let problem = f.arena.freeze_bv_problem(&[root; 115]).unwrap();
    assert_eq!(resources::preflight(&problem, &b, &control()), Ok(811));
    assert!(compile_bv(&problem, &b, &control()).is_ok());
}

#[test]
fn calibrated_charge_admits_a_problem_just_under_the_legacy_variable_bound() {
    let mut f = Fixture::new(63, 1);
    let root = f.arena.intern_bv_equal(f.words[0], f.words[0]).unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let mut b = budget();
    b.max_vars = 64;
    b.max_work = 10_000;
    assert!(resources::preflight(&problem, &b, &control()).is_ok());
    assert!(compile_bv(&problem, &b, &control()).is_ok());
}

#[test]
fn calibrated_charge_keeps_the_legacy_variable_bound_refusal() {
    let mut f = Fixture::new(65, 1);
    let root = f.arena.intern_bv_equal(f.words[0], f.words[0]).unwrap();
    let problem = f.arena.freeze_bv_problem(&[root]).unwrap();
    let mut b = budget();
    b.max_vars = 64;
    b.max_work = 10_000;
    assert!(resources::preflight(&problem, &b, &control()).is_ok());
    assert!(matches!(
        compile_bv(&problem, &b, &control()),
        Err(ComposeError::Lower(AigError::Exhausted {
            kind: AigBudgetKind::Vars,
            needed: 65,
            allowed: 64
        }))
    ));
}

#[test]
fn retained_slot_growth_preserves_address_capacity_and_checked_addition() {
    use crate::check_control::ResourceKind;
    let allowed = resources::MAX_RETAINED_SLOTS;
    assert_eq!(allowed, isize::MAX as usize / std::mem::size_of::<usize>());
    assert_eq!(
        resources::charge_slots(allowed - 1, 1, &control()),
        Ok(allowed)
    );
    for (used, additional) in [(allowed, 1), (usize::MAX, 1)] {
        let control = control();
        assert_eq!(
            resources::charge_slots(used, additional, &control),
            Err(ComposeError::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Memory
            )))
        );
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }
}
