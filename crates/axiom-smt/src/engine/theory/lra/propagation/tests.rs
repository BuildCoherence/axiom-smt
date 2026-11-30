use super::*;
use crate::engine::lit::Var;
use crate::query::CheckLimits;

fn table(
    premise: Relation,
    endpoint: i64,
    target: Relation,
    target_endpoint: i64,
) -> (AtomTable, Literal, Literal) {
    let mut table = AtomTable::new(1).unwrap();
    let x = Expression {
        terms: vec![(0, rational(1))],
        constant: rational(0),
    };
    let value = |at| Expression {
        terms: Vec::new(),
        constant: rational(at),
    };
    let source = table.intern(&x, premise, &value(endpoint)).unwrap();
    let target = table.intern(&x, target, &value(target_endpoint)).unwrap();
    (table, source, target)
}

fn has_proposal(premise: Relation, endpoint: i64, target: Relation, target_endpoint: i64) -> bool {
    let (table, source, target) = table(premise, endpoint, target, target_endpoint);
    let mut solver = AtomSolver::new(table);
    solver.assert(source).unwrap();
    let proposals = BoundPropagation::new()
        .proposals(&solver, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    for proposal in &proposals {
        recheck_proposal(solver.table(), proposal);
    }
    proposals.iter().any(|proposal| proposal.target == target)
}

#[test]
fn same_form_propagation_preserves_strict_endpoints_and_equality_polarity() {
    assert!(has_proposal(Relation::Less, 3, Relation::LessEqual, 3));
    assert!(!has_proposal(Relation::LessEqual, 3, Relation::Less, 3));
    assert!(has_proposal(
        Relation::Greater,
        3,
        Relation::GreaterEqual,
        3
    ));
    assert!(!has_proposal(
        Relation::GreaterEqual,
        3,
        Relation::Greater,
        3
    ));
    assert!(has_proposal(Relation::LessEqual, 2, Relation::Less, 3));
    assert!(!has_proposal(
        Relation::LessEqual,
        3,
        Relation::LessEqual,
        2
    ));
    assert!(has_proposal(Relation::Less, 3, Relation::Distinct, 3));
    assert!(!has_proposal(Relation::LessEqual, 3, Relation::Equal, 3));
    assert!(!has_proposal(Relation::Distinct, 3, Relation::Less, 3));
}

#[test]
fn same_form_propagation_matches_negative_scaled_forms() {
    let mut table = AtomTable::new(2).unwrap();
    let mut form = Expression {
        terms: vec![(0, rational(-2)), (1, rational(4))],
        constant: rational(0),
    };
    let zero = Expression::zero();
    let premise = table.intern(&form, Relation::Less, &zero).unwrap();
    form.terms = vec![(0, rational(1)), (1, rational(-2))];
    let target = table.intern(&form, Relation::GreaterEqual, &zero).unwrap();
    let other = table
        .intern(
            &Expression {
                terms: vec![(0, rational(1))],
                constant: rational(0),
            },
            Relation::GreaterEqual,
            &zero,
        )
        .unwrap();
    let mut solver = AtomSolver::new(table);
    solver.assert(premise).unwrap();
    let proposals = BoundPropagation::new()
        .proposals(&solver, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(proposals.iter().any(|proposal| proposal.target == target));
    assert!(!proposals.iter().any(|proposal| proposal.target == other));
    for proposal in proposals {
        recheck_proposal(solver.table(), &proposal);
    }
}

#[test]
fn optional_propagation_work_never_returns_after_backtracking() {
    let (table, source, _) = table(Relation::Less, 3, Relation::LessEqual, 3);
    let mut solver = AtomSolver::new(table);
    let control = CheckControl::new(&CheckLimits::default());
    let mut state = BoundPropagation::new();
    solver.push();
    state.push();
    solver.assert(source).unwrap();
    assert!(!state.proposals(&solver, &control).unwrap().is_empty());
    let spent = state.remaining;
    solver.pop(1).unwrap();
    state.pop(1, solver.assertion_order().len());
    assert_eq!(state.remaining, spent);
    state.remaining = 0;
    solver.assert(source).unwrap();
    assert!(state.proposals(&solver, &control).unwrap().is_empty());
    assert_eq!(state.remaining, 0);
}

#[test]
fn same_form_propagation_skips_true_targets_and_rechecks_after_pop() {
    let (table, source, target) = table(Relation::Less, 3, Relation::LessEqual, 3);
    let mut solver = AtomSolver::new(table);
    let mut state = BoundPropagation::new();
    let control = CheckControl::new(&CheckLimits::default());
    solver.push();
    state.push();
    solver.assert(source).unwrap();
    solver.assert(target).unwrap();
    assert!(state.proposals(&solver, &control).unwrap().is_empty());
    solver.pop(1).unwrap();
    state.pop(1, solver.assertion_order().len());
    solver.push();
    state.push();
    solver.assert(source).unwrap();
    solver.assert(target.complement()).unwrap();
    let proposals = state.proposals(&solver, &control).unwrap();
    assert!(proposals.iter().any(|proposal| proposal.target == target));
    for proposal in &proposals {
        recheck_proposal(solver.table(), proposal);
    }
    solver.pop(1).unwrap();
    state.pop(1, solver.assertion_order().len());
    solver.assert(source).unwrap();
    let proposals = state.proposals(&solver, &control).unwrap();
    assert!(proposals.iter().any(|proposal| proposal.target == target));
    for proposal in &proposals {
        recheck_proposal(solver.table(), proposal);
    }
}

#[test]
#[should_panic(expected = "propagation premises and negated target must be inconsistent")]
fn propagation_recheck_rejects_a_bad_premise() {
    let (table, source, target) = table(Relation::LessEqual, 3, Relation::Less, 3);
    let premise = (0..table.bound_count())
        .map(|tag| table.bound(tag as u32).unwrap())
        .find(|bound| bound.literal == source)
        .unwrap()
        .tag;
    let negative = (0..table.bound_count())
        .map(|tag| table.bound(tag as u32).unwrap())
        .find(|bound| bound.literal == target.complement())
        .unwrap()
        .tag;
    recheck_proposal(
        &table,
        &Proposal {
            target,
            premises: vec![(premise, rational(1)), (negative, rational(1))],
        },
    );
}

fn empty_evidence(target: Lit, premise: Lit) -> Option<RealArithmeticEvidence> {
    Some(RealArithmeticEvidence::Conflict {
        clause: checked::clause(&[target, !premise]),
        rows: Box::new([]),
        bounds: Box::new([]),
        premises: Box::new([]),
    })
}

#[test]
fn checked_bound_propagation_preserves_root_reasons_across_pop() {
    let mut state = BoundPropagation::new();
    let root = Var(1).pos();
    let premise = Var(0).pos();
    let key = state.insert(root, vec![premise], empty_evidence(root, premise));
    state.push();
    let branch = Var(3).pos();
    let discarded = state.insert(
        branch,
        vec![Var(2).pos()],
        empty_evidence(branch, Var(2).pos()),
    );
    state.pop(1, 1);
    let mut out = Vec::new();
    state.explain(key, &mut out);
    assert_eq!(out, vec![premise]);
    assert!(!state.by_key.contains_key(&discarded));
    assert_eq!(state.reasons.len(), 1);
    state.push();
    let fresh = state.insert(
        branch,
        vec![Var(2).pos()],
        empty_evidence(branch, Var(2).pos()),
    );
    assert_ne!(fresh, discarded);
    assert!(is_propagation_key(fresh));
    assert!(!is_propagation_key(ExplanationKey(7)));
    assert!(!is_propagation_key(ExplanationKey(1 << 31)));
    state.pop(1, 1);
    assert_eq!(state.reasons.len(), 1);
}

#[test]
fn live_reason_capacity_returns_after_nested_backtracking() {
    let (table, source, _) = table(Relation::Less, 3, Relation::LessEqual, 3);
    let mut solver = AtomSolver::new(table);
    solver.assert(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut state = BoundPropagation::new();
    let premise = Var(0).pos();
    let target = Var(1).pos();
    let root = state.insert(target, vec![premise], None);
    state.push();
    let middle = state.insert(target, vec![premise], None);
    state.push();
    while state.available() > 0 {
        state.insert(target, vec![premise], None);
    }
    let spent = state.remaining;
    assert!(state.proposals(&solver, &control).unwrap().is_empty());
    assert_eq!(state.remaining, spent);
    state.pop(1, 1);
    assert_eq!(state.available(), MAX_LIVE_REASONS - 2);
    assert!(!state.proposals(&solver, &control).unwrap().is_empty());
    let fresh = state.insert(target, vec![premise], None);
    assert_ne!(fresh, middle);
    let mut out = Vec::new();
    state.explain(root, &mut out);
    state.explain(middle, &mut out);
    assert_eq!(out, vec![premise, premise]);
    state.pop(1, 1);
    assert_eq!(state.available(), MAX_LIVE_REASONS - 1);
    assert!(!state.by_key.contains_key(&fresh));
    assert!(!state.by_key.contains_key(&middle));
    state.explain(root, &mut Vec::new());
    state.pop(0, 1);
    assert_eq!(state.reasons.len(), 1);
}

#[test]
fn exhausted_reason_key_namespace_never_wraps_after_pop() {
    let mut state = BoundPropagation::new();
    state.issued = REASON_TAG - 1;
    let target = Var(1).pos();
    state.push();
    let last = state.insert(target, vec![Var(0).pos()], None);
    assert!(is_propagation_key(last));
    assert_eq!(last.0, (1 << 31) - 1);
    assert_eq!(state.available(), 0);
    state.pop(1, 0);
    assert_eq!(state.available(), 0);
    assert!(!state.by_key.contains_key(&last));
}

#[test]
fn propagation_lookup_rejects_changed_keys_targets_and_clauses() {
    let mut state = BoundPropagation::new();
    let target = Var(1).pos();
    let premise = Var(0).pos();
    let key = state.insert(target, vec![premise], empty_evidence(target, premise));
    let owner = PluginId::new(1);
    let clause = vec![target, !premise];
    let binding = causal::Binding::new(owner, key, clause.clone());
    let reversed = vec![!premise, target];
    let record = state.witness(owner, binding.clone(), &reversed).unwrap();
    assert!(record.is_bound_to(owner, &reversed));
    assert!(state
        .witness(PluginId::new(2), binding.clone(), &clause)
        .is_none());
    assert!(state
        .witness(
            owner,
            causal::Binding::new(owner, ExplanationKey(key.0 + 1), clause.clone()),
            &clause
        )
        .is_none());
    assert!(state
        .witness(owner, binding.clone(), &[!target, !premise])
        .is_none());
    assert!(state.witness(owner, binding, &[target, target]).is_none());
    let mut changed = record;
    let TheoryWitnessEvidence::ArithmeticPropagation { target, .. } = &mut changed.evidence else {
        unreachable!()
    };
    *target = !*target;
    assert!(!changed.is_bound_to(owner, &reversed));
}

#[test]
fn native_implication_reasons_cannot_supply_checked_witnesses() {
    let mut state = BoundPropagation::new();
    let target = Var(1).pos();
    let premise = Var(0).pos();
    let key = state.insert(target, vec![premise], None);
    let mut out = Vec::new();
    state.explain(key, &mut out);
    assert_eq!(out, vec![premise]);
    let owner = PluginId::new(1);
    let clause = vec![target, !premise];
    assert!(state
        .witness(
            owner,
            causal::Binding::new(owner, key, clause.clone()),
            &clause
        )
        .is_none());
}

#[test]
fn unsupported_width_coefficients_and_stops_do_not_infer() {
    let huge = ExactRational::parse(&(rug::Integer::from(1) << 4096u32).to_string()).unwrap();
    for (width, coefficient, endpoint) in [
        (65, rational(1), rational(0)),
        (2, huge.clone(), rational(0)),
        (1, rational(1), huge),
    ] {
        let mut table = AtomTable::new(width).unwrap();
        let form = Expression {
            terms: (0..width)
                .map(|at| {
                    (
                        at,
                        if at == 0 {
                            rational(1)
                        } else {
                            coefficient.clone()
                        },
                    )
                })
                .collect(),
            constant: rational(0),
        };
        let value = Expression {
            terms: Vec::new(),
            constant: endpoint,
        };
        let source = table.intern(&form, Relation::Less, &value).unwrap();
        table.intern(&form, Relation::LessEqual, &value).unwrap();
        let mut solver = AtomSolver::new(table);
        solver.assert(source).unwrap();
        let mut state = BoundPropagation::new();
        assert!(state
            .proposals(&solver, &CheckControl::new(&CheckLimits::default()))
            .unwrap()
            .is_empty());
    }
    let (table, source, _) = table(Relation::Less, 3, Relation::LessEqual, 3);
    let mut solver = AtomSolver::new(table);
    solver.assert(source).unwrap();
    let control = CheckControl::new(&CheckLimits::default()).within_work(0);
    assert!(BoundPropagation::new()
        .proposals(&solver, &control)
        .is_err());
}
