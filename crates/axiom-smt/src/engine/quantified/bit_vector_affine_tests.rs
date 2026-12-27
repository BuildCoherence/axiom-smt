use super::*;

#[test]
fn nested_equalities_must_keep_inner_dependencies() {
    use crate::session::CheckStatus;
    for (offset, answer) in [("(bvneg z)", CheckStatus::Unsat), ("#x0", CheckStatus::Sat)] {
        let source = format!(
            "(declare-const t (_ BitVec 4))
             (declare-const u (_ BitVec 4))
             (assert (distinct t u))
             (assert (forall ((x (_ BitVec 4)))
                (or (forall ((y (_ BitVec 4)))
                        (= (bvadd x #x3 y (bvneg y)) u))
                    (exists ((z (_ BitVec 4)))
                        (distinct (bvadd x z #x3 {offset}) t)))))
             (check-sat)"
        );
        assert_eq!(tests::run(&source).1, [answer], "{source}");
    }
}

#[test]
fn affine_instances_reach_the_captured_bv_pipeline() {
    let (mut session, _) = tests::run(
        "(declare-const t (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (not (= (bvadd (bvmul #x00000004 x) (bvmul #x00000008 y)) t))))
        (assert (not (forall ((a (_ BitVec 32)) (b (_ BitVec 32)) (c (_ BitVec 32)))
            (not (= (bvadd (bvadd (bvmul #x00000004 a) (bvmul #x00000008 b))
                (bvmul #x0000000c c)) t)))))",
    );
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(snapshot.config().logic, Logic::QfBv);
    assert!(matches!(
        solve_inner(
            &snapshot,
            &CheckControl::new(&CheckLimits::default()),
            None,
            128,
            false
        ),
        Ok(Outcome::Unsat(_))
    ));
}

fn refuted(source: &str) -> bool {
    let (mut session, _) = tests::run(source);
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering.limit_lemmas(LEMMAS);
    let mut instances = comparison::Instances::default();
    instances
        .seed_balanced(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    instances
        .extend_affine(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    lowering.skolemize_all(&control).unwrap();
    instances
        .extend_affine(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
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
fn affine_instances_leave_zero_nonlinear_and_unconstructible_forms_to_search() {
    for source in [
        "(assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvadd (bvmul #x0 x) (bvmul #x0 y)) #x1))))
        (assert (not (forall ((a (_ BitVec 4)) (b (_ BitVec 4)))
            (not (= (bvadd a b) #x1)))))",
        "(declare-const t (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvmul x y) t))))
        (assert (not (forall ((a (_ BitVec 4)) (b (_ BitVec 4)))
            (not (= (bvadd a b) t)))))",
        "(declare-const t (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvsub (bvmul #x4 x) (bvmul #x8 y)) t))))
        (assert (not (forall ((a (_ BitVec 4)) (b (_ BitVec 4)) (c (_ BitVec 4)))
            (not (= (bvsub (bvmul #x4 a)
                (bvsub (bvmul #x8 b) (bvmul #xc c))) t)))))",
    ] {
        assert!(!refuted(source));
    }
}

#[test]
fn affine_instances_combine_correlated_witnesses_with_even_coefficients() {
    assert!(refuted(
        "(declare-const t (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (not (= (bvadd (bvmul #x00000004 x) (bvmul #x00000008 y)) t))))
        (assert (not (forall ((a (_ BitVec 32)) (b (_ BitVec 32)) (c (_ BitVec 32)))
            (not (= (bvadd (bvadd (bvmul #x00000004 a) (bvmul #x00000008 b))
                (bvmul #x0000000c c)) t)))))"
    ));
}

#[test]
fn equal_weight_transfers_preserve_the_full_antecedent() {
    for (extra, contradictory) in [("#x00", true), ("(bvmul #x04 z)", false)] {
        let source = format!(
            "(declare-const t (_ BitVec 8))
             (assert (exists ((a (_ BitVec 8)) (b (_ BitVec 8)))
                (= (bvadd (bvmul #x04 a) (bvmul #x08 b)) t)))
             (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)) (z (_ BitVec 8)))
                (or (distinct (bvadd (bvmul #x04 x) (bvmul #x08 y) (bvmul #x04 z)) t)
                    (= (bvadd (bvmul #x04 x) (bvmul #x08 y) {extra}) t))))"
        );
        assert_eq!(refuted(&source), contradictory, "{source}");
    }
}

#[test]
fn affine_instances_preserve_captured_nary_addition_arity() {
    assert!(refuted(
        "(declare-const t (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (distinct (bvadd (bvmul #x00000004 x) (bvmul #x00000008 y) #x00000001) t)))
        (assert (not (forall ((a (_ BitVec 32)) (b (_ BitVec 32)) (c (_ BitVec 32)))
            (distinct (bvadd (bvmul #x00000004 a) (bvmul #x00000008 b)
                (bvmul #x0000000c c) #x00000001) t))))"
    ));
}

#[test]
fn affine_instances_preserve_sign_orientation_and_binder_order() {
    for width in [1, 4, 32, 65] {
        let source = format!("(declare-const t (_ BitVec {width}))
            (assert (forall ((x (_ BitVec {width})) (y (_ BitVec {width})))
                (not (= (bvsub (bvneg x) y) t))))
            (assert (not (forall ((a (_ BitVec {width})) (b (_ BitVec {width})) (c (_ BitVec {width})))
                (not (= t (bvsub a (bvadd b c)))))))");
        assert!(refuted(&source), "width {width}");
    }
}

#[test]
fn affine_instances_do_not_cancel_noninvertible_coefficients() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x1))
        (assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvadd (bvmul #x4 x) (bvmul #x8 y)) t))))
        (assert (not (forall ((a (_ BitVec 4)) (b (_ BitVec 4)))
            (not (= (bvadd a b) t)))))";
    assert!(!refuted(source));
    assert_eq!(
        tests::run(&format!("{source}(check-sat)")).1,
        [crate::session::CheckStatus::Sat]
    );
}

#[test]
fn affine_instances_follow_new_sources_and_respect_cancellation() {
    let (mut session, _) = tests::run(
        "(declare-const t (_ BitVec 8))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
            (not (= (bvadd x y) t))))",
    );
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut instances = comparison::Instances::default();
    instances
        .extend_affine(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    lowering.skolemize_all(&control).unwrap();
    instances
        .extend_affine(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        instances.extend_affine(&mut snapshot, &mut lowering, LEMMAS, &stopped),
        Err(Incomplete::Stopped(_))
    ));
}

#[test]
fn affine_negation_availability_is_not_expanded_by_comparison_inverses() {
    for captured_negation in [false, true] {
        for comparison_first in [false, true] {
            let mut source = String::from(
                "(declare-const s (_ BitVec 32))(declare-const t (_ BitVec 32))
                (declare-const wide (_ BitVec 65))
                (assert (= (bvmul wide wide) (bvmul wide wide)))
                (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                    (not (= x y))))
                (assert (not (forall ((a (_ BitVec 32)) (b (_ BitVec 32)))
                    (not (= (bvadd a (_ bv1 32)) b)))))
                (assert (forall ((z (_ BitVec 32))) (not (= (bvadd z s) t))))",
            );
            if captured_negation {
                source.push_str("(assert (= (bvneg s) (bvneg s)))");
            }
            let (mut session, _) = tests::run(&source);
            let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let control = CheckControl::new(&CheckLimits::default());
            let mut lowering = Lowering::of_query(&snapshot).unwrap();
            lowering.skolemize_all(&control).unwrap();
            let mut instances = comparison::Instances::default();
            if comparison_first {
                let before = lowering.lemmas.len();
                instances
                    .extend(
                        &mut snapshot,
                        &mut lowering,
                        (&HashMap::new(), &HashMap::new()),
                        LEMMAS,
                        &control,
                    )
                    .unwrap();
                assert!(lowering.lemmas.len() > before);
            }
            let before = lowering.lemmas.len();
            instances
                .extend_affine(&mut snapshot, &mut lowering, LEMMAS, &control)
                .unwrap();
            assert_eq!(
                lowering.lemmas.len() > before,
                captured_negation,
                "captured_negation={captured_negation}, comparison_first={comparison_first}"
            );
            let mut checker = QuantifiedChecker::new(&snapshot);
            for step in lowering
                .certificate_with(&snapshot, EVALUATION_NODES as u64, &control)
                .unwrap()
            {
                checker
                    .step(step, &InstanceBudget::default(), &control)
                    .unwrap();
            }
        }
    }
}
