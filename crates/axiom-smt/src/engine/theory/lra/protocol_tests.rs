#![cfg(test)]

use crate::engine::euf::FuncId;
use crate::engine::lit::{LBool, Lit, Var};
use crate::engine::lra::atoms::loop_tests::parse_problem;

use super::super::{FinalCheck, Theory, TheoryCtx, TheoryRequests, TheoryValueKind};
use super::tests::{control, hub, node_input, ID, PIVOT_BUDGET};
use super::*;

fn assign(values: &mut [LBool], literal: Lit) {
    values[literal.index()] = LBool::True;
    values[(!literal).index()] = LBool::False;
}

#[test]
fn attempt_pivots_accumulate_across_callbacks_and_backtracking() {
    for pop in [false, true] {
        for cap in [None, Some(2)] {
            let problem = parse_problem("cap\tconjunctions\t4\tG:1,1,0,0:0:0,0,0,0:1;G:0,0,1,1:0:0,0,0,0:1\ta,0;a,1\t0,1\tsat");
            let input = node_input(&problem);
            let mut hub = hub(input.clone(), control(), 2);
            hub.arithmetic_mut(ID).attempt_pivot_budget = cap;
            let count = hub.arithmetic(ID).solver.table().atom_count();
            let mut values = vec![LBool::Undef; count * 2];
            let first = hub.atom_view(input.atoms[0].0).unwrap().lit;
            let second = hub.atom_view(input.atoms[1].0).unwrap().lit;
            let first_depth = u32::from(pop);
            if pop {
                hub.push_level();
            }
            assign(&mut values, first);
            let mut requests = TheoryRequests::default();
            let mut cx = TheoryCtx::for_search(&values, first_depth, &mut requests, &[], 20);
            hub.assert_lits(&[first], &mut cx);
            assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
            assert_eq!(hub.arithmetic(ID).cost.pivots, 1);
            if pop {
                hub.pop_levels(1);
            }
            assign(&mut values, second);
            let mut requests = TheoryRequests::default();
            let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 20);
            hub.assert_lits(&[second], &mut cx);
            let result = hub.final_check(&mut cx);
            assert_eq!(hub.arithmetic(ID).cost.pivots, 2);
            if cap.is_some() {
                assert_eq!(
                    result,
                    FinalCheck::Incomplete(HubIncompleteReason {
                        plugin: ID,
                        kind: IncompleteKind::LraPivotBudget { pivot_budget: 1 },
                    })
                );
            } else {
                assert_eq!(result, FinalCheck::Done);
            }
        }
    }
}

#[test]
fn final_check_rejects_an_emitted_split_without_a_delivered_strict_branch() {
    let problem = parse_problem("split\tconjunctions\t2\tD:1,0:0:0,0:0\ta,0\t0,0\tsat");
    let input = node_input(&problem);
    let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let initial_variables = hub.arithmetic(ID).solver.table().atom_count();
    let capacity = u32::try_from(initial_variables + 2).unwrap();
    let mut values = vec![LBool::Undef; initial_variables * 2];
    let disequality = hub.atom_view(input.atoms[0].0).unwrap().lit;
    assign(&mut values, disequality);
    let mut first_requests = TheoryRequests::default();
    {
        let mut cx = TheoryCtx::for_search(&values, 0, &mut first_requests, &[], capacity);
        hub.assert_lits(&[disequality], &mut cx);
        assert!(!cx.in_conflict());
    }
    assert_eq!(first_requests.lemmas().count(), 1);
    assert_eq!(first_requests.fresh_atoms(), 2);
    assert_eq!(hub.arithmetic(ID).cost.splits, 1);
    assert_eq!(hub.arithmetic(ID).emitted_splits.len(), 1);
    assert_eq!(hub.arithmetic(ID).solver.asserted().len(), 1);
    let split = first_requests.lemmas().next().unwrap();
    assert_eq!(split.len(), 3);
    assert_eq!(split[2], !disequality);
    let strict = [split[0], split[1]];
    let fresh = usize::try_from(first_requests.fresh_atoms()).unwrap();
    values.resize((initial_variables + fresh) * 2, LBool::Undef);
    for literal in strict {
        assert_eq!(values[literal.index()], LBool::Undef);
        assert_eq!(values[(!literal).index()], LBool::Undef);
    }
    let checks = hub.arithmetic(ID).cost.checks;
    let mut final_requests = TheoryRequests::default();
    let outcome = {
        let mut cx = TheoryCtx::for_final_check(&values, 0, &mut final_requests, &[], capacity);
        hub.final_check(&mut cx)
    };
    assert_eq!(
        outcome,
        FinalCheck::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LraUnresolvedSplit,
        }),
    );
    assert_eq!(hub.arithmetic(ID).cost.checks, checks + 1);
    assert_eq!(hub.arithmetic(ID).cost.splits, 1);
    assert_eq!(hub.arithmetic(ID).solver.asserted().len(), 1);
    assert!(final_requests.is_empty());
}

#[test]
fn real_merge_incompleteness_hides_a_previously_feasible_value() {
    let problem = parse_problem("merge\tconjunctions\t2\tG:1,0:0:0,0:0\ta,0\t0,0\tsat");
    let input = node_input(&problem);
    let mut hub = hub(input.clone(), control(), PIVOT_BUDGET);
    let initial_variables = hub.arithmetic(ID).solver.table().atom_count();
    let capacity = u32::try_from(initial_variables + 1).unwrap();
    let equality = Var(u32::try_from(initial_variables).unwrap()).pos();
    let x = input.variables[0];
    let y = input.variables[1];
    let left = hub
        .intern_term(x, input.real, ENodeRole::Shared, FuncId(0), &[])
        .unwrap();
    let right = hub
        .intern_term(y, input.real, ENodeRole::Shared, FuncId(1), &[])
        .unwrap();
    let atom = input.arena.borrow_mut().intern_equality_atom(x, y).unwrap();
    let kind = input.arena.borrow().atom(atom).unwrap();
    hub.register_equality_atom(atom, kind, equality, left, right)
        .unwrap();
    let bound = hub.atom_view(input.atoms[0].0).unwrap().lit;
    let mut values = vec![LBool::Undef; (initial_variables + 1) * 2];
    assign(&mut values, bound);
    let mut requests = TheoryRequests::default();
    {
        let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], capacity);
        hub.assert_lits(&[bound], &mut cx);
        assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    }
    assert!(requests.is_empty());
    assert!(hub.arithmetic(ID).solver.model().is_ok());
    assert!(matches!(
        hub.arithmetic(ID).value(x),
        Some(TheoryValue {
            kind: TheoryValueKind::Real(_),
            ..
        })
    ));
    assert!(matches!(
        hub.value(x).unwrap().kind,
        TheoryValueKind::Real(_)
    ));
    hub.push_level();
    assign(&mut values, equality);
    let mut requests = TheoryRequests::default();
    {
        let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], capacity);
        hub.assert_lits(&[equality], &mut cx);
        assert_eq!(
            hub.final_check(&mut cx),
            FinalCheck::Incomplete(HubIncompleteReason {
                plugin: ID,
                kind: IncompleteKind::RealMerge,
            }),
        );
    }
    assert!(hub.arithmetic(ID).interrupted.is_none());
    assert_eq!(
        hub.arithmetic(ID).incomplete,
        Some(IncompleteKind::RealMerge)
    );
    assert!(hub.arithmetic(ID).solver.model().is_ok());
    assert_eq!(hub.arithmetic(ID).value(x), None);
    assert!(matches!(
        hub.value(x).unwrap().kind,
        TheoryValueKind::EClass(_)
    ));
}
