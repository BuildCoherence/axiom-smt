use super::*;

fn captured(source: &str) -> (Session, QuerySnapshot) {
    let (mut session, _) = super::tests::run(source);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (session, snapshot)
}

fn refuted(source: &str, budget: usize) -> bool {
    refuted_with_model(source, budget, None)
}

fn refuted_with_model(source: &str, budget: usize, value: Option<u64>) -> bool {
    let (_session, mut snapshot) = captured(source);
    let control = CheckControl::new(&CheckLimits::default());
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering.limit_lemmas(budget);
    let mut instances = comparison::Instances::default();
    let mut constants = HashMap::new();
    if let Some(value) = value {
        let (declaration, signature) = snapshot
            .live_declarations()
            .find(|(_, signature)| {
                signature.arguments.is_empty()
                    && snapshot.bit_vector_width(signature.result) == Some(8)
            })
            .unwrap();
        assert_eq!(snapshot.bit_vector_width(signature.result), Some(8));
        constants.insert(declaration, Value::Word(Word::from_u64(8, value)));
    }
    let outcome = instances.extend(
        &mut snapshot,
        &mut lowering,
        (&constants, &HashMap::new()),
        budget,
        &control,
    );
    assert!(matches!(
        outcome,
        Ok(()) | Err(Incomplete::Budget | Incomplete::Lemmas)
    ));
    let mut checker = QuantifiedChecker::new(&snapshot);
    let mut facts = Vec::new();
    for step in lowering
        .certificate_with(&snapshot, EVALUATION_NODES as u64, &control)
        .unwrap()
    {
        facts.extend(
            checker
                .step(step, &InstanceBudget::default(), &control)
                .unwrap(),
        );
    }
    let ground = checker
        .ground_query(
            &facts,
            &InstanceBudget {
                nodes: EVALUATION_NODES as u64,
            },
            &control,
        )
        .unwrap();
    checker.ground_bv_refuted(ground, &control).is_ok() && checker.finalize().is_ok()
}

#[test]
fn symbolic_comparison_boundaries_refute_signed_and_unsigned_limits() {
    for (relation, limit) in [
        ("bvslt", "#x80000000"),
        ("bvsle", "#x80000000"),
        ("bvult", "#x00000000"),
        ("bvule", "#x00000000"),
    ] {
        let guard = if relation.ends_with("lt") {
            format!("(assert (distinct t {limit}))")
        } else {
            String::new()
        };
        let source = format!(
            "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
            (assert (= (bvadd s (bvneg s)) #x00000000)){guard}
            (assert (forall ((x (_ BitVec 32))) (not ({relation} (bvadd x s) t))))"
        );
        assert!(refuted(&source, 2), "{relation}");
    }
}

#[test]
fn symbolic_inverse_paths_preserve_order_and_nested_bijections() {
    for expression in [
        "(bvadd x s)",
        "(bvadd s x)",
        "(bvsub x s)",
        "(bvsub s x)",
        "(bvxor x s)",
        "(bvnot x)",
        "(bvneg x)",
        "(bvneg (bvadd (bvxor x s) s))",
    ] {
        let source = format!(
            "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
            (assert (= (bvadd s (bvneg s)) #x00000000))
            (assert (forall ((x (_ BitVec 32))) (not (= {expression} t))))"
        );
        assert!(refuted(&source, 1), "{expression}");
    }
}

#[test]
fn numeric_odd_multiplication_refutes_literal_targets_at_narrow_and_wide_widths() {
    for width in [1, 4, 32, 64, 65] {
        let coefficient = if width == 1 { 1 } else { 3 };
        let source = format!(
            "(assert (forall ((x (_ BitVec {width})))
                (not (= (bvmul (_ bv{coefficient} {width}) x) (_ bv1 {width})))))"
        );
        assert!(refuted(&source, 1), "width {width}");
    }
}

#[test]
fn numeric_inverse_model_values_are_proposals_and_not_extra_facts() {
    let source = "(declare-const t (_ BitVec 8))(assert (= t #x05))
        (assert (forall ((x (_ BitVec 8))) (not (= (bvmul #x03 x) t))))";
    assert!(refuted_with_model(source, 1, Some(5)));
    assert!(!refuted_with_model(source, 1, Some(6)));
}

#[test]
fn symbolic_even_and_zero_coefficients_do_not_refute_satisfiable_queries() {
    for coefficient in [0, 2, 4] {
        let source = format!(
            "(declare-const t (_ BitVec 4))(assert (= t #x1))
            (assert (forall ((x (_ BitVec 4))) (not (= (bvmul (_ bv{coefficient} 4) x) t))))"
        );
        assert!(!refuted(&source, 8), "coefficient {coefficient}");
        let (_, answers) = super::tests::run(&format!("{source}(check-sat)"));
        assert_eq!(answers, [crate::session::CheckStatus::Sat]);
    }
}

#[test]
fn symbolic_instances_reuse_not_addition_when_subtraction_is_absent() {
    assert!(refuted(
        "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
        (assert (= (bvnot s) (bvnot s)))
        (assert (forall ((x (_ BitVec 32))) (not (= (bvadd x s) t))))",
        1
    ));
}

#[test]
fn symbolic_instances_extend_missing_negation_without_changing_originals() {
    assert!(refuted(
        "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32))) (not (= (bvadd x s) t))))",
        1
    ));
}

#[test]
fn symbolic_instances_skip_repeated_bound_variables_and_closed_expressions() {
    for body in [
        "(not (= (bvadd x x) #x00000001))",
        "(not (= (bvadd s #x00000001) t))",
    ] {
        let source = format!(
            "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
            (assert (forall ((x (_ BitVec 32))) {body}))"
        );
        assert!(!refuted(&source, 8));
    }
}

#[test]
fn symbolic_strict_endpoint_wrap_does_not_refute_a_valid_universal() {
    for (relation, target) in [
        ("bvslt", "#x80000000"),
        ("bvsgt", "#x7fffffff"),
        ("bvult", "#x00000000"),
        ("bvugt", "#xffffffff"),
    ] {
        let source = format!(
            "(declare-const s (_ BitVec 32))
            (assert (= (bvadd s (bvneg s)) #x00000000))
            (assert (forall ((x (_ BitVec 32))) (not ({relation} (bvadd x s) {target}))))"
        );
        assert!(!refuted(&source, 8), "{relation}");
    }
}

#[test]
fn symbolic_instances_follow_newly_closed_nested_atoms() {
    let (_, answers) = super::tests::run(
        "(declare-const c (_ BitVec 32))(declare-const t (_ BitVec 32))
        (assert (= (bvadd c (bvneg c)) #x00000000))
        (assert (exists ((y (_ BitVec 32))) (forall ((x (_ BitVec 32)))
            (not (= (bvadd x (bvadd y c)) t)))))
        (check-sat)",
    );
    assert_eq!(answers, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn symbolic_instance_search_observes_cancellation() {
    let (_session, mut snapshot) = captured(
        "(declare-const s (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8))) (not (= (bvneg x) s))))",
    );
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    assert!(matches!(
        comparison::Instances::default().extend(
            &mut snapshot,
            &mut lowering,
            (&HashMap::new(), &HashMap::new()),
            LEMMAS,
            &CheckControl::new(&limits)
        ),
        Err(Incomplete::Stopped(_))
    ));
}

#[test]
fn deep_symbolic_candidates_preserve_ordinary_counterexample_progress() {
    let mut source = String::new();
    for index in 0..40 {
        source.push_str(&format!(
            "(declare-const c{index} (_ BitVec 3))(assert (= c{index} #b000))"
        ));
    }
    source.push_str(
        "(declare-const s (_ BitVec 3))(declare-const t (_ BitVec 3))
        (assert (= s #b001))(assert (= t #b101))",
    );
    let nest = |term: &str| format!("{}{}{}", "(bvneg ".repeat(260), term, ")".repeat(260));
    source.push_str(&format!(
        "(assert (forall ((x (_ BitVec 3))) (not (= {} {}))))(check-sat)",
        nest("(bvadd x s)"),
        nest("t")
    ));
    let (_, answers) = super::tests::run(&source);
    assert_eq!(answers, [crate::session::CheckStatus::Unsat]);
}
