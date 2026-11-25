use super::*;
use crate::engine::encode::retained_continuation::{search_append, UnsealedAnswer};

#[test]
fn scoped_append_duplicate_root_clauses_answer_equal_to_fresh() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(check-sat)";
    let suffix = "(push 1)(assert (and (or p q) (or q p)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    assert_eq!(first.scope().depth, 0);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, suffix);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("scoped append must retain the owner"),
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let graph = &result.retired.owner().solver.certificate.structural_capture;
    let mut duplicate = None;
    for (record, recipe) in graph.introductions().iter().enumerate() {
        if let IntroductionRecipe::Root { clauses, .. } = recipe {
            for (ordinal, body) in clauses.iter().enumerate() {
                let mut body = body.to_vec();
                body.sort_unstable();
                for other in clauses.iter().skip(ordinal + 1) {
                    let mut other = other.to_vec();
                    other.sort_unstable();
                    if body == other {
                        duplicate = Some((record, body.clone()));
                    }
                }
            }
        }
    }
    let (record, _) = duplicate.expect("the driven lowering emits duplicate root ordinals");
    let metadata = graph.metadata().get(&record).unwrap();
    assert!(metadata.validate_for(&second).is_ok());
    assert_eq!(metadata.guards().len(), 1);
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("scoped disjunction must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let (_, independent, independent_control) =
        prepared_script(&(script.replace("(check-sat)", "") + suffix));
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh scoped disjunction must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn scoped_replay_same_body_from_another_scope_record_refuses() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(push 1)(assert (or q p))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert!(ReplayPlan::build(&capture, &census).is_ok());
    let roots: Vec<_> = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .filter_map(|(position, clause)| {
            let IntroductionRecipe::Root { clauses, .. } =
                &capture.graph().introductions()[clause.record]
            else {
                return None;
            };
            let body = &clauses[clause.ordinal as usize];
            (body.len() == 2).then_some((position, clause.record, clause.artifact, body.to_vec()))
        })
        .collect();
    assert_eq!(roots.len(), 2);
    assert_ne!(roots[0].1, roots[1].1);
    assert_ne!(roots[0].2, roots[1].2);
    let mut left = roots[0].3.clone();
    let mut right = roots[1].3.clone();
    left.sort_unstable();
    right.sort_unstable();
    assert_eq!(left, right);
    let a = &capture.graph().metadata()[&roots[0].1];
    let b = &capture.graph().metadata()[&roots[1].1];
    assert_ne!(a.validity(), b.validity());
    assert_ne!(a.guards(), b.guards());
    // Substitute another actually accepted scope record's artifact association.
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(roots[1].0, roots[0].2);
    capture.reseal_counts_for_test();
    assert!(matches!(
        ReplayPlan::build(&capture, &census),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
        ))
    ));
}

#[test]
fn scoped_replay_an_actual_different_nonselector_clause_refuses() {
    use crate::engine::encode::replay_plan::ReplayPlan;
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert (and (or p q) (or p r)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert!(ReplayPlan::build(&capture, &census).is_ok());
    let rows: Vec<_> = capture
        .graph()
        .clauses()
        .iter()
        .enumerate()
        .filter_map(|(position, clause)| {
            let IntroductionRecipe::Root { clauses, .. } =
                &capture.graph().introductions()[clause.record]
            else {
                return None;
            };
            (clauses.len() == 2).then_some((position, clause.record, clause.ordinal))
        })
        .collect();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].1, rows[1].1);
    let IntroductionRecipe::Root { clauses, .. } = &capture.graph().introductions()[rows[0].1]
    else {
        unreachable!()
    };
    let mut a = clauses[rows[0].2 as usize].to_vec();
    let mut b = clauses[rows[1].2 as usize].to_vec();
    a.sort_unstable();
    b.sort_unstable();
    assert_ne!(a, b);
    let (_, _, _, view) = census.planning_context();
    assert!(a
        .iter()
        .chain(&b)
        .all(|literal| !view.is_selector(literal.var())));
    // Substitute a different emitted ordinal; neither body is manufactured.
    capture
        .graph_mut_for_test()
        .set_clause_ordinal_to(rows[0].0, rows[1].2);
    capture.reseal_counts_for_test();
    assert!(matches!(
        ReplayPlan::build(&capture, &census),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    ));
}

#[test]
fn scoped_replay_a_really_retired_selector_refuses_raw_binding() {
    use crate::engine::artifact::ArtifactError;
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q))(push 1)(assert (or q r))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let second;
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let retired_guard = owner.solver.certificate.structural_capture.metadata().values()
        .find(|metadata| matches!(metadata.validity(), ValidityContext::Scoped(scope) if scope.scope_id() == first.scope().id))
        .unwrap().guards()[0];
    (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (_, mut solver) = replay_pair(owner, &second, &control);
    let view = solver.checked_selector_view(&second).unwrap();
    assert!(view.is_selector(retired_guard.var()));
    assert!(!view.active_guard(retired_guard));
    let (artifact, mut raw) = {
        let census = solver.checked_occurrences(&second).unwrap();
        let (_, emission, _) = census
            .planning_records()
            .find(|(_, emission, admin)| {
                !admin && emission.semantic().len() == 2 && !emission.artifact().is_local()
            })
            .unwrap();
        (emission.artifact(), emission.raw().to_vec())
    };
    let guard = raw
        .iter_mut()
        .find(|literal| view.is_selector(literal.var()))
        .unwrap();
    assert!(view.active_guard(*guard));
    // Replace the emitted live guard with the guard retired by the real pop.
    *guard = retired_guard;
    assert!(matches!(
        solver.bind_checked_raw_emission(&second, &raw, artifact),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

fn scoped_duplicate_body_fault_refuses(add_guard: bool) {
    use crate::engine::encode::replay_plan::ReplayPlan;
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (and (or p q) (or q p)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert!(ReplayPlan::build(&capture, &census).is_ok());
    let record = capture.graph().introductions().iter().position(|recipe|
        matches!(recipe, IntroductionRecipe::Root { clauses, .. } if clauses.len() == 2)).unwrap();
    let guard = capture.graph().metadata()[&record].guards()[0];
    let IntroductionRecipe::Root { clauses, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[record]
    else {
        unreachable!()
    };
    let extra = if add_guard { guard } else { clauses[1][0] };
    let mut body = clauses[1].to_vec();
    body.push(extra);
    clauses[1] = body.into_boxed_slice();
    capture.reseal_counts_for_test();
    assert!(matches!(
        ReplayPlan::build(&capture, &census),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
        ))
    ));
}

#[test]
fn scoped_duplicate_with_a_different_full_guard_body_refuses() {
    scoped_duplicate_body_fault_refuses(true);
}

#[test]
fn scoped_duplicate_with_a_different_literal_multiplicity_refuses() {
    scoped_duplicate_body_fault_refuses(false);
}

#[test]
fn scoped_replay_duplicate_root_literal_orders_answer_equal_to_fresh() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or q r))(push 1)(assert (and (or p q) (or q p)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let graph = &owner.solver.certificate.structural_capture;
    let clauses = graph
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::Root { clauses, .. } if clauses.len() == 2 => Some(clauses),
            _ => None,
        })
        .expect("the driven root emits two ordinals");
    assert_ne!(clauses[0], clauses[1], "the accepted literal lists differ");
    let mut left = clauses[0].to_vec();
    let mut right = clauses[1].to_vec();
    left.sort_unstable();
    right.sort_unstable();
    assert_eq!(left, right, "the accepted bodies are equal as multisets");
    assert_ne!(
        clauses[1].as_ref(),
        right.as_slice(),
        "the second accepted list needs sorting"
    );
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("the duplicate ordinals must replay"),
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("the retained duplicate root must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let (_, independent, independent_control) = prepared_script(script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("the fresh duplicate root must be SAT");
    };
    retained_driver_model(&independent, candidate);
}
