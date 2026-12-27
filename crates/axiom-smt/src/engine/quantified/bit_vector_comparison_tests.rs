use super::*;

#[test]
fn unsigned_range_pairs_preserve_interior_holes_and_excluded_endpoints() {
    use crate::session::CheckStatus;
    for (cut, status) in [("#x87", CheckStatus::Unsat), ("#x90", CheckStatus::Sat)] {
        let query = format!(
            "(define-fun top () (_ BitVec 8) (bvsub #x91 #x01))
             (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
                (=> (and (bvuge x #x53) (bvult x #x74)
                         (bvule #x80 y) (bvugt top y))
                    (let ((m (ite (bvugt x y) x y)))
                        (or (bvult m {cut}) (bvugt m {cut}))))))
             (check-sat)"
        );
        assert_eq!(super::tests::run(&query).1, [status], "{query}");
    }
}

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
fn one_divisor_instance_attains_the_largest_proper_remainder() {
    let source = "(declare-const s (_ BitVec 4))
        (assert (forall ((d (_ BitVec 4)))
            (not (= (ite (= d #x0) s (bvurem s d))
                    (bvlshr (bvsub s #x1) #x1)))))";
    assert!(refuted(&format!("{source}(assert (distinct s #x0))"), 1));
    // Zero has no proper remainder.
    assert!(!refuted(source, 1));
}

#[test]
fn guarded_remainder_preimages_are_checked_at_narrow_and_wide_widths() {
    for width in [4, 65] {
        let limit = if width == 4 { 4 } else { 16 };
        let source = format!(
            "(declare-const p Bool)(declare-const t (_ BitVec {width}))
             (assert (bvult t (_ bv{limit} {width})))
             (assert (forall ((x (_ BitVec {width})))
                 (not (= (ite p (bvurem x (_ bv{limit} {width})) x) t))))"
        );
        assert!(refuted(&source, 1), "width {width}");
    }
}

#[test]
fn guarded_and_remainder_proposals_do_not_authorize_infeasible_images() {
    for source in [
        "(declare-const p Bool)(assert (not p))
         (assert (forall ((x (_ BitVec 4)))
             (not (= (ite p x #x0) #x1))))",
        "(assert (forall ((x (_ BitVec 4)))
             (not (= (bvurem x #x4) #x4))))",
    ] {
        assert!(!refuted(source, 8));
        assert_eq!(
            super::tests::run(&format!("{source}(check-sat)")).1,
            [crate::session::CheckStatus::Sat]
        );
    }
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

#[test]
fn guarded_remainder_instances_reject_corrupted_vectors_and_clauses() {
    use crate::certify::quantified::{ClaimNode, QuantifiedStep};
    let (_, mut snapshot) = captured(
        "(declare-const p Bool)(declare-const t (_ BitVec 4))
         (assert (bvult t #x4))
         (assert (forall ((x (_ BitVec 4)))
             (not (= (ite p (bvurem x #x4) x) t))))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    comparison::Instances::default()
        .extend(
            &mut snapshot,
            &mut lowering,
            (&HashMap::new(), &HashMap::new()),
            LEMMAS,
            &control,
        )
        .unwrap();
    for vector in [false, true] {
        let mut checker = QuantifiedChecker::new(&snapshot);
        let mut rejected = false;
        for mut step in lowering.certificate(&snapshot).unwrap() {
            if let QuantifiedStep::InstanceLemma(claim) = &mut step {
                let corrupt = ClaimNode::Ground {
                    operator: Operator::BoolConst(false),
                    sort: snapshot.bool_sort(),
                    arguments: Box::new([]),
                };
                if vector {
                    claim.vector[0] = corrupt;
                } else {
                    claim.clause = corrupt;
                }
                assert!(checker
                    .step(step, &InstanceBudget::default(), &control)
                    .is_err());
                rejected = true;
                break;
            }
            checker
                .step(step, &InstanceBudget::default(), &control)
                .unwrap();
        }
        assert!(rejected);
    }
}

#[test]
fn indexed_and_concatenation_preimages_preserve_binder_widths() {
    for width in [4, 65] {
        let wide = width + 3;
        for (expression, target) in [
            ("((_ extract 2 0) x)".to_owned(), "(_ bv1 3)".to_owned()),
            ("((_ extract 3 1) x)".to_owned(), "(_ bv1 3)".to_owned()),
            (
                "((_ zero_extend 3) x)".to_owned(),
                format!("(_ bv1 {wide})"),
            ),
            (
                "((_ sign_extend 3) x)".to_owned(),
                format!("(bvnot (_ bv0 {wide}))"),
            ),
            ("(concat x (_ bv0 3))".to_owned(), format!("(_ bv8 {wide})")),
            ("(concat (_ bv0 3) x)".to_owned(), format!("(_ bv1 {wide})")),
        ] {
            let source = format!(
                "(assert (forall ((x (_ BitVec {width}))) (not (= {expression} {target}))))"
            );
            assert!(refuted(&source, 1), "width {width}, {expression}");
        }
    }
}

#[test]
fn projected_candidates_do_not_prove_restricted_images_surjective() {
    for (expression, target) in [
        ("((_ zero_extend 4) x)", "#xff"),
        ("((_ sign_extend 4) x)", "#x10"),
        ("(concat #x1 x)", "#x23"),
        ("(concat x #x1)", "#x32"),
    ] {
        let source =
            format!("(assert (forall ((x (_ BitVec 4))) (not (= {expression} {target}))))");
        assert!(!refuted(&source, 8));
        assert_eq!(
            super::tests::run(&format!("{source}(check-sat)")).1,
            [crate::session::CheckStatus::Sat],
            "{expression}"
        );
    }
}

#[test]
fn correlated_projected_addition_refutes_all_target_words() {
    let (mut session, snapshot) = captured(
        "(declare-const t (_ BitVec 32))
         (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
             (not (= ((_ extract 31 0)
                 (bvadd ((_ sign_extend 32) x) ((_ sign_extend 32) y))) t))))",
    );
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(3)),
        ..Default::default()
    };
    assert_eq!(
        session.check(&[], limits).unwrap(),
        crate::session::CheckStatus::Unsat
    );
    assert!(snapshot.original_view().is_ok());
}

#[test]
fn projection_overlays_reject_wrong_result_widths_and_foreign_sorts() {
    use crate::query::quantified::OriginalCaptureError;
    use crate::term::BitVectorOperator as O;
    let mut session = private_session();
    session.set_logic(Logic::Bv).unwrap();
    let narrow = session.bit_vector_sort(4).unwrap();
    let wide = session.bit_vector_sort(8).unwrap();
    let variable = session.bound_variable(0, narrow).unwrap();
    let extended = session
        .bit_vector_apply(O::ZeroExtend(4), &[variable])
        .unwrap();
    let zero = session.bit_vector_literal("0", 8).unwrap();
    let body = session
        .construct(Operator::Equal, &[extended, zero])
        .unwrap();
    let root = session.forall(narrow, body).unwrap();
    session.assert(root, None).unwrap();
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot
        .extend_bit_vector_projection(wide, narrow, O::Extract(3, 0))
        .is_ok());
    assert!(snapshot
        .extend_bit_vector_projection(narrow, wide, O::ZeroExtend(4))
        .is_ok());
    assert_eq!(
        snapshot.extend_bit_vector_projection(wide, wide, O::Extract(3, 0)),
        Err(OriginalCaptureError::ForeignSource)
    );
    assert_eq!(
        snapshot.extend_bit_vector_projection(narrow, narrow, O::ZeroExtend(4)),
        Err(OriginalCaptureError::ForeignSource)
    );
    assert_eq!(
        snapshot.extend_bit_vector_projection(narrow, wide, O::Add),
        Err(OriginalCaptureError::ForeignSource)
    );
    let mut foreign = private_session();
    let foreign = foreign.bit_vector_sort(4).unwrap();
    assert_eq!(
        snapshot.extend_bit_vector_projection(foreign, wide, O::ZeroExtend(4)),
        Err(OriginalCaptureError::ForeignSource)
    );
}

#[test]
fn projected_comparison_boundaries_use_the_expression_width() {
    for width in [4, 65] {
        for (relation, target) in [("bvult", 1), ("bvslt", 0)] {
            let source = format!(
                "(assert (forall ((x (_ BitVec {width})))
                    (not ({relation} ((_ extract 3 1) x) (_ bv{target} 3)))))"
            );
            assert!(refuted(&source, 8), "{relation}, width {width}");
        }
    }
    for (relation, target) in [("bvult", 0), ("bvslt", 4)] {
        let source = format!(
            "(assert (forall ((x (_ BitVec 4)))
                (not ({relation} ((_ extract 3 1) x) (_ bv{target} 3)))))"
        );
        assert!(!refuted(&source, 8));
        assert_eq!(
            super::tests::run(&format!("{source}(check-sat)")).1,
            [crate::session::CheckStatus::Sat]
        );
    }
}
