use super::*;

fn proposal(source: &str, integer: bool, effort: usize) -> (Transport, Lowering, usize) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let transport = Transport::capture(source, integer, &control)
        .unwrap_or_else(|error| panic!("{source}: {error}"));
    let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
    lowering.limit_lemmas(INSTANCE_LIMIT);
    let inventory = lowering.ground_terms_with(&control).unwrap();
    let mut sorts: Vec<_> = inventory.keys().copied().collect();
    sorts.sort_unstable_by_key(|sort| format!("{sort:?}"));
    let probes: Vec<_> = sorts
        .iter()
        .flat_map(|sort| inventory[sort].iter().cloned())
        .collect();
    let query = ground(
        &transport,
        integer,
        &[],
        lowering.atom_count(),
        lowering.roots(),
        &probes,
        None,
        &control,
    )
    .unwrap();
    let (answer, model) = decide(query.source(), integer, Rc::clone(&control), false).unwrap();
    assert_eq!(answer, ScriptAnswer::Sat);
    let saved = saved_model(
        &transport,
        &lowering,
        &query,
        &model.unwrap(),
        &probes,
        &control,
    )
    .unwrap();
    let count = lowering
        .select_conflict_instances(&saved, &probes, INSTANCE_LIMIT, effort, &control)
        .unwrap();
    (transport, lowering, count)
}

#[test]
fn arithmetic_conflicts_use_observed_numeric_applications() {
    for (logic, sort, integer) in [("QF_UFLIA", "Int", true), ("QF_UFLRA", "Real", false)] {
        for relation in [">", ">="] {
            let source = format!("(set-logic {logic})(declare-const a {sort})(declare-fun f ({sort}) {sort})(assert (= a 2))(assert (= (f a) 1))(assert (forall ((x {sort})) ({relation} (f x) x)))");
            let (transport, lowering, count) = proposal(&source, integer, ENUMERATION_LIMIT);
            assert!(count > 0);
            assert!(lowering.witness_sorts().is_empty());
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            assert!(finish(&transport, &lowering, integer, &control).unwrap().0);
            assert!(check(&source, integer, control).unwrap().is_some());
        }
    }
}

#[test]
fn arithmetic_unit_instance_keeps_unknown_predicate_literal() {
    let source = "(set-logic QF_UFLIA)(declare-const a Int)(declare-fun p (Int) Bool)(assert (= a 1))(assert (forall ((x Int)) (or (< x 0) (p x))))";
    let (transport, lowering, count) = proposal(source, true, ENUMERATION_LIMIT);
    assert!(count > 0);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(!finish(&transport, &lowering, true, &control).unwrap().0);
    assert!(check(source, true, control).unwrap().is_none());
}

#[test]
fn arithmetic_proposals_leave_unobserved_functions_unknown() {
    let source = "(set-logic QF_UFLIA)(declare-const a Int)(declare-fun f (Int) Int)(assert (= a 1))(assert (forall ((x Int)) (> (f x) x)))";
    let (_, lowering, count) = proposal(source, true, ENUMERATION_LIMIT);
    assert_eq!(count, 0);
    assert!(lowering.lemmas().is_empty());
}

#[test]
fn arithmetic_search_effort_exhaustion_adds_no_instance() {
    let source = "(set-logic QF_UFLIA)(declare-const a Int)(declare-fun f (Int) Int)(assert (= a 2))(assert (= (f a) 1))(assert (forall ((x Int)) (> (f x) x)))";
    let (_, lowering, count) = proposal(source, true, 0);
    assert_eq!(count, 0);
    assert!(lowering.lemmas().is_empty());
}

#[test]
fn arithmetic_relations_evaluate_nested_exact_operations() {
    for body in [
        "(< (+ x 1) x)",
        "(<= (- x 1) (- x 2))",
        "(> (* 2 x) (* 3 x))",
        "(>= (abs (- x)) (+ x 1))",
        "(> (/ x 2) x)",
    ] {
        let integer = body.contains("abs");
        let (logic, sort) = if integer {
            ("QF_UFLIA", "Int")
        } else {
            ("QF_UFLRA", "Real")
        };
        let source = format!("(set-logic {logic})(declare-const a {sort})(assert (= a 2))(assert (forall ((x {sort})) {body}))");
        let (transport, lowering, count) = proposal(&source, integer, ENUMERATION_LIMIT);
        assert!(count > 0, "{body}");
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(
            finish(&transport, &lowering, integer, &control).unwrap().0,
            "{body}"
        );
    }
}

#[test]
fn arithmetic_model_false_activation_is_selective_and_idempotent() {
    let source = "(set-logic QF_UFLIA)(declare-fun f (Int) Int)(assert (exists ((x Int)) (> (f x) x)))(assert (forall ((y Int)) (= y y)))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let transport = Transport::capture(source, true, &control).unwrap();
    let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
    let query = ground(
        &transport,
        true,
        &[],
        lowering.atom_count(),
        lowering.roots(),
        &[],
        None,
        &control,
    )
    .unwrap();
    let (answer, model) = decide(query.source(), true, Rc::clone(&control), false).unwrap();
    assert_eq!(answer, ScriptAnswer::Sat);
    let saved = saved_model(
        &transport,
        &lowering,
        &query,
        &model.unwrap(),
        &[],
        &control,
    )
    .unwrap();
    lowering.limit_lemmas(0);
    assert_eq!(
        lowering.activate_false_atoms(&saved, &control),
        Err(Incomplete::Lemmas)
    );
    assert!(lowering.lemmas().is_empty());
    lowering.limit_lemmas(INSTANCE_LIMIT);
    lowering.activate_false_atoms(&saved, &control).unwrap();
    assert_eq!(lowering.lemmas().len(), 1);
    assert_eq!(lowering.witness_sorts().len(), 1);
    lowering.activate_false_atoms(&saved, &control).unwrap();
    assert_eq!(lowering.lemmas().len(), 1);
}

#[test]
fn arithmetic_true_relations_do_not_propose_false_instances() {
    for body in [
        "(< x (+ x 1))",
        "(<= x (+ x 1) (+ x 2))",
        "(> (+ x 1) x)",
        "(>= (abs x) x)",
    ] {
        let integer = body.contains("abs");
        let (logic, sort) = if integer {
            ("QF_UFLIA", "Int")
        } else {
            ("QF_UFLRA", "Real")
        };
        let source = format!("(set-logic {logic})(declare-const a {sort})(assert (= a 2))(assert (forall ((x {sort})) {body}))");
        let (_, lowering, count) = proposal(&source, integer, ENUMERATION_LIMIT);
        assert_eq!(count, 0, "{body}");
        assert!(lowering.lemmas().is_empty());
    }
}

#[test]
fn arithmetic_conflict_joins_uf_rows_before_numeric_guards() {
    let source = "(set-logic QF_UFLIA)(declare-const a Int)(declare-fun f (Int) Int)(assert (= a 2))(assert (= (f a) 3))(assert (forall ((x Int) (y Int)) (=> (> y x) (distinct (f x) y))))";
    let (transport, lowering, count) = proposal(source, true, ENUMERATION_LIMIT);
    assert!(count > 0);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(finish(&transport, &lowering, true, &control).unwrap().0);
}

#[test]
fn arithmetic_conflict_batch_precedes_irrelevant_cartesian_instances() {
    let mut source = String::from("(set-logic QF_UFLIA)(declare-const a Int)(assert (= a 2))");
    for index in 0..100 {
        source.push_str(&format!(
            "(declare-fun f{index} (Int) Int)(assert (forall ((x Int)) (> (f{index} x) x)))"
        ));
    }
    source.push_str("(assert (= (f0 a) 1))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(check(&source, true, control).unwrap().is_some());
}

#[test]
fn arithmetic_observation_import_retains_cancellation() {
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        Model::observed(
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Box::<Arithmetic>::default(),
            &control
        ),
        Err(Incomplete::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
}

#[test]
fn arithmetic_model_uses_observed_disequality_within_source_sorts() {
    let source = "(set-logic QF_UFLIA)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (distinct a b))(assert (forall ((x U)) (= x a)))";
    let (transport, lowering, count) = proposal(source, true, ENUMERATION_LIMIT);
    assert!(count > 0);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(finish(&transport, &lowering, true, &control).unwrap().0);
    assert!(check(source, true, control).unwrap().is_some());
}

#[test]
fn arithmetic_conflicts_retain_rows_with_composite_numeric_arguments() {
    for (logic, sort, integer, argument) in [
        ("QF_UFLIA", "Int", true, "(+ a 1)"),
        ("QF_UFLRA", "Real", false, "(/ a 2)"),
    ] {
        let source = format!("(set-logic {logic})(declare-const a {sort})(declare-fun f ({sort}) {sort})(assert (= a 3))(assert (= (f {argument}) (- 1)))(assert (forall ((x {sort})) (> (f x) 0)))");
        let (transport, lowering, count) = proposal(&source, integer, ENUMERATION_LIMIT);
        assert!(count > 0);
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(finish(&transport, &lowering, integer, &control).unwrap().0);
        assert!(check(&source, integer, control).unwrap().is_some());
    }
}

#[test]
fn arithmetic_unit_instances_evaluate_fresh_numeric_arguments() {
    let source = "(set-logic QF_UFLIA)(declare-fun p (Int) Bool)(assert (p 1))(assert (forall ((x Int)) (=> (p x) (p (+ x 2)))))";
    let (transport, lowering, count) = proposal(source, true, ENUMERATION_LIMIT);
    assert!(count > 0);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(!finish(&transport, &lowering, true, &control).unwrap().0);
}

#[test]
fn arithmetic_unit_batches_close_a_numeric_successor_chain() {
    let source = "(set-logic QF_UFLIA)(declare-fun p (Int) Bool)(assert (p 1))(assert (not (p 7)))(assert (forall ((x Int)) (=> (p x) (p (+ x 2)))))";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(check(source, true, control).unwrap().is_some());
}
