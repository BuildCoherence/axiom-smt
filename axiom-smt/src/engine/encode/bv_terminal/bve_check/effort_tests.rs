use super::*;

fn control() -> CheckControl {
    CheckControl::new(&crate::query::CheckLimits::default())
}

fn large_plan(gated: bool) -> (BitBlast<u32>, sat::bve::Plan, Vec<Var>) {
    let [p, a, b, c, d] = [Var(0), Var(1), Var(2), Var(3), Var(4)];
    let mut clauses = Vec::new();
    if gated {
        clauses.extend([
            vec![p.pos(), a.neg(), b.neg()],
            vec![p.neg(), a.pos()],
            vec![p.neg(), b.pos()],
        ]);
        for _ in 0..101 {
            clauses.push(vec![p.pos(), c.pos()]);
            clauses.push(vec![p.neg(), d.pos()]);
        }
    } else {
        for _ in 0..101 {
            clauses.push(vec![p.pos(), a.pos()]);
        }
        for _ in 0..101 {
            clauses.push(vec![p.neg(), b.pos()]);
        }
        clauses.extend(std::iter::repeat_n(vec![d.pos()], 128));
    }
    let frozen = vec![a, b, c, d];
    let payload = BitBlast {
        wires: vec![],
        identities: vec![],
        var_of: vec![],
        roots: vec![],
        num_vars: 5,
        clauses: clauses
            .iter()
            .map(|clause| clause.iter().copied().map(Into::into).collect())
            .collect(),
    };
    let plan = sat::bve::plan(5, &clauses, &frozen, &control()).unwrap();
    assert_eq!(plan.steps.len(), 1);
    assert_eq!(plan.steps[0].pivot, p);
    let positive = plan.steps[0]
        .removed
        .iter()
        .filter(|&&id| plan.clauses[id].contains(&p.pos()))
        .count();
    assert!(positive > 100 && plan.steps[0].removed.len() - positive > 100);
    (payload, plan, frozen)
}

#[test]
fn high_occurrence_plans_require_exact_resolvents_and_full_rup() {
    let (payload, mut plan, frozen) = large_plan(false);
    let control = control();
    let input = boolean_input(&payload, &control).unwrap();
    assert!(check(&input, &payload, &plan, &frozen, &control).is_ok());
    let (_, parents) = plan.steps[0].added[0];
    let index = plan.clauses.len();
    plan.clauses.push(vec![Var(1).neg()]);
    plan.live.push(true);
    plan.steps[0].added.push((index, parents));
    let mut coverage = Coverage::default();
    let mut clause = Vec::new();
    assert!(check_coverage(&plan, &plan.steps[0], &control, &mut coverage, &mut clause).is_ok());
    assert!(resolve_into(
        &plan.clauses[parents[0]],
        &plan.clauses[parents[1]],
        Var(0),
        &control,
        &mut clause
    )
    .unwrap());
    assert_ne!(clause, plan.clauses[index]);
    assert!(check(&input, &payload, &plan, &frozen, &control).is_err());
    let mut prefix = Prefix::new(&input, &control).unwrap();
    let mut hints = Vec::new();
    for parent in parents {
        let step = prefix.builder.step(CertificateRule::SatRootLowering {
            occurrence: InputOccurrence::Assertion(input.snapshot.assertions()[parent].id),
            clauses: Box::new([payload.clauses[parent].to_vec().into_boxed_slice()]),
        });
        hints.push(AcceptedClauseId::new(prefix.submit(step).unwrap(), 0));
    }
    let valid = [1, 2].map(|variable| Literal {
        atom: AtomRef::SatVariable(variable),
        positive: true,
    });
    let step = prefix.builder.rup(
        Box::new(valid),
        hints.clone().into_boxed_slice(),
        ScopeId::FULL,
    );
    assert!(prefix.submit(step).is_ok());
    let step = prefix.builder.rup(
        Box::new([Literal {
            atom: AtomRef::SatVariable(1),
            positive: false,
        }]),
        hints.into_boxed_slice(),
        ScopeId::FULL,
    );
    assert!(prefix.submit(step).is_err());
}

#[test]
fn high_occurrence_coverage_rejects_missing_dp_and_gate_resolvents() {
    for gated in [false, true] {
        let (payload, mut plan, frozen) = large_plan(gated);
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        assert!(check(&input, &payload, &plan, &frozen, &control).is_ok());
        let (last, _) = plan.steps[0].added.pop().unwrap();
        assert_eq!(last, plan.clauses.len() - 1);
        plan.clauses.pop();
        plan.live.pop();
        assert!(check(&input, &payload, &plan, &frozen, &control).is_err());
    }
}

#[test]
fn high_occurrence_plans_reject_a_partially_removed_pivot() {
    for gated in [false, true] {
        let (payload, mut plan, frozen) = large_plan(gated);
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        plan.steps[0].removed.pop();
        assert!(check(&input, &payload, &plan, &frozen, &control).is_err());
    }
}

#[test]
fn high_occurrence_checker_exhaustion_never_accepts_a_partial_prefix() {
    let (payload, plan, frozen) = large_plan(false);
    let input = boolean_input(&payload, &control()).unwrap();
    let larger_control = control().within_work(1_000_000);
    let control = control().within_work(10_000);
    assert!(matches!(
        check(&input, &payload, &plan, &frozen, &control),
        Err(Reason::Stopped(_))
    ));
    assert!(check(&input, &payload, &plan, &frozen, &larger_control).is_ok());
    assert_eq!(larger_control.poll(), Ok(()));
}

#[test]
fn repeated_implied_additions_cannot_grow_the_clause_count() {
    let p = Var(0);
    let a = Var(1);
    let b = Var(2);
    let clauses = vec![vec![p.pos(), a.pos()], vec![p.neg(), b.pos()]];
    let payload = BitBlast {
        wires: vec![],
        identities: vec![],
        var_of: vec![],
        roots: vec![],
        num_vars: 3,
        clauses: clauses
            .iter()
            .map(|clause| clause.iter().copied().map(Into::into).collect())
            .collect(),
    };
    let mut plan = sat::bve::plan(3, &clauses, &[a, b], &control()).unwrap();
    assert_eq!(plan.steps[0].added.len(), 1);
    let added = plan.clauses.last().unwrap().clone();
    for _ in 0..2 {
        let index = plan.clauses.len();
        plan.clauses.push(added.clone());
        plan.live.push(true);
        plan.steps[0].added.push((index, [0, 1]));
    }
    let control = control();
    let input = boolean_input(&payload, &control).unwrap();
    assert!(check(&input, &payload, &plan, &[a, b], &control).is_err());
}
