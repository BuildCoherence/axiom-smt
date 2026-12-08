use super::*;
use crate::engine::quantified::bit_vector::tests::run;

fn prepared(source: &str) -> (QuerySnapshot, Lowering, Instances) {
    let (mut session, _) = run(source);
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering.skolemize_all(&control).unwrap();
    let mut instances = Instances::default();
    instances
        .extend(
            &mut snapshot,
            &mut lowering,
            (&HashMap::new(), &HashMap::new()),
            LEMMAS,
            &control,
        )
        .unwrap();
    (snapshot, lowering, instances)
}

fn refuted(snapshot: &QuerySnapshot, lowering: &Lowering) -> bool {
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(snapshot);
    let mut facts = Vec::new();
    for step in lowering
        .certificate_with(snapshot, EVALUATION_NODES as u64, &control)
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

fn evaluated(snapshot: &QuerySnapshot, formula: &Formula, assignments: &[(&str, u64)]) -> Integer {
    let constants = snapshot
        .live_declarations()
        .filter_map(|(declaration, signature)| {
            let value = assignments
                .iter()
                .find(|(name, _)| *name == signature.name)?;
            let width = snapshot.bit_vector_width(signature.result)?;
            Some((declaration, Value::Word(Word::from_u64(width, value.1))))
        })
        .collect();
    let Some(Value::Word(word)) = closed_value(
        snapshot,
        formula,
        &constants,
        &HashMap::new(),
        &CheckControl::new(&CheckLimits::default()),
        0,
    ) else {
        panic!("closed word candidate must evaluate");
    };
    integer(&word)
}

#[test]
fn bounded_symbolic_and_uses_a_checked_projected_witness() {
    for width in [4, 65] {
        let source = format!(
            "(declare-const s (_ BitVec {width})) (declare-const t (_ BitVec {width}))
            (declare-const lo (_ BitVec {width})) (declare-const hi (_ BitVec {width}))
            (assert (= (bvor (bvnot lo) hi) (bvnot (_ bv0 {width}))))
            (assert (distinct
                (and (= (bvand s t) t)
                    (= (bvand s hi (bvxnor lo hi)) (bvand t (bvxnor lo hi))))
                (exists ((x (_ BitVec {width})))
                    (and (= (bvand hi x) x) (= x (bvor lo x)) (= (bvand x s) t)))))"
        );
        let (snapshot, lowering, _) = prepared(&source);
        assert!(refuted(&snapshot, &lowering), "width {width}");
    }
}

#[test]
fn bounded_arithmetic_shift_witnesses_cover_ordinary_and_saturated_counts() {
    for width in [4, 65] {
        for shift in [1, width] {
            let source = format!(
                "(declare-const s (_ BitVec {width})) (declare-const t (_ BitVec {width}))
                (declare-const lo (_ BitVec {width})) (declare-const hi (_ BitVec {width}))
                (assert (= s (_ bv{shift} {width})))
                (assert (= (bvor (bvnot lo) hi) (bvnot (_ bv0 {width}))))
                (assert (distinct
                    (and (=> (bvult s (_ bv{width} {width})) (= (bvashr (bvshl t s) s) t))
                         (=> (bvuge s (_ bv{width} {width}))
                             (or (= t (_ bv0 {width})) (= t (bvnot (_ bv0 {width})))))
                         (= (bvand (bvashr hi s) t) t)
                         (= (bvor (bvashr lo s) t) t))
                    (exists ((x (_ BitVec {width})))
                        (and (= (bvand hi x) x) (= (bvor lo x) x) (= (bvashr x s) t)))))"
            );
            let (snapshot, lowering, _) = prepared(&source);
            assert!(
                refuted(&snapshot, &lowering),
                "width {width}, shift {shift}"
            );
        }
    }
}

#[test]
fn left_associated_bound_masks_use_every_operand() {
    let source = "(declare-const t (_ BitVec 4)) (declare-const s (_ BitVec 4))
        (declare-const lo1 (_ BitVec 4)) (declare-const lo2 (_ BitVec 4))
        (declare-const hi1 (_ BitVec 4)) (declare-const hi2 (_ BitVec 4))
        (assert (= t #x4)) (assert (= s #x4))
        (assert (= lo1 #x1)) (assert (= lo2 #x2))
        (assert (= hi1 #xf)) (assert (= hi2 #x7))
        (assert (forall ((x (_ BitVec 4)))
            (not (and (= (bvand x s) t)
                (= (bvor lo1 x lo2) x) (= x (bvand hi1 x hi2))))))";
    let (snapshot, lowering, _) = prepared(source);
    let first = lowering
        .sources
        .iter()
        .find(|source| !source.skolem)
        .unwrap();
    assert_eq!(
        evaluated(
            &snapshot,
            &first.tuple[0],
            &[
                ("t", 4),
                ("s", 4),
                ("lo1", 1),
                ("lo2", 2),
                ("hi1", 15),
                ("hi2", 7)
            ]
        ),
        7
    );
    assert!(refuted(&snapshot, &lowering));
}

#[test]
fn nested_and_or_and_arithmetic_candidates_stay_checked() {
    let source = "(declare-const s (_ BitVec 4)) (declare-const r (_ BitVec 4))
        (declare-const c (_ BitVec 4)) (declare-const t (_ BitVec 4))
        (assert (= s #xf)) (assert (= r #x0)) (assert (= t c))
        (assert (= (bvneg c) (bvneg c)))
        (assert (forall ((x (_ BitVec 4)))
            (not (= (bvadd (bvor (bvand x s) r) c) t))))";
    let (snapshot, lowering, _) = prepared(source);
    assert!(refuted(&snapshot, &lowering));
}

#[test]
fn shift_value_preimages_use_genuine_typed_operations() {
    for width in [4, 65] {
        for (operator, target) in [("bvshl", 4), ("bvlshr", 4), ("bvashr", 3)] {
            let source = format!(
                "(assert (forall ((x (_ BitVec {width})))
                    (not (= ({operator} x (_ bv1 {width})) (_ bv{target} {width})))))"
            );
            let (snapshot, lowering, _) = prepared(&source);
            assert!(refuted(&snapshot, &lowering), "{operator}, width {width}");
        }
    }
}

#[test]
fn shifted_comparisons_take_the_preimage_of_the_order_extreme() {
    for width in [4, 65] {
        let max = format!("(bvlshr (bvnot (_ bv0 {width})) (_ bv1 {width}))");
        let ones = format!("(bvnot (_ bv0 {width}))");
        for (shifted, bound, relation) in [
            ("bvshl", max.as_str(), "bvsge"),
            ("bvshl", ones.as_str(), "bvuge"),
            ("bvlshr", ones.as_str(), "bvuge"),
        ] {
            // The condition under which some x reaches t; x = bound >> s (or << s) is the witness.
            let source = format!(
                "(declare-const s (_ BitVec {width})) (declare-const t (_ BitVec {width}))
                (assert ({relation} (bvand ({shifted} {bound} s) {bound}) t))
                (assert (forall ((x (_ BitVec {width}))) (not ({relation} ({shifted} x s) t))))"
            );
            let (snapshot, lowering, _) = prepared(&source);
            assert!(
                refuted(&snapshot, &lowering),
                "{shifted} {relation}, width {width}"
            );
        }
    }
}

#[test]
fn power_of_two_dividend_candidates_cover_both_signed_targets() {
    for (operator, targets) in [("bvudiv", [3, 7]), ("bvsdiv", [3, 13])] {
        for target in targets {
            let source = format!(
                "(assert (forall ((x (_ BitVec 4)))
                    (not (= ({operator} x #x2) (_ bv{target} 4)))))"
            );
            let (snapshot, lowering, _) = prepared(&source);
            assert!(refuted(&snapshot, &lowering), "{operator}, target {target}");
        }
    }
    let source = "(assert (forall ((x (_ BitVec 4)))
        (not (and (bvule x #x7) (= (bvsdiv x #x2) #x3)))))";
    let (_, answers) = run(&format!("{source}(check-sat)"));
    assert_eq!(answers, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn invalid_divisors_are_skipped_and_insoluble_targets_do_not_refute() {
    for (operator, divisor) in [("bvudiv", 0), ("bvudiv", 3), ("bvsdiv", 8), ("bvsdiv", 14)] {
        let (_, lowering, _) = prepared(&format!(
            "(assert (forall ((x (_ BitVec 4)))
                (not (= ({operator} x (_ bv{divisor} 4)) #x1))))"
        ));
        assert!(
            !lowering.sources.iter().any(|source| !source.skolem),
            "{operator}, divisor {divisor}"
        );
    }
    for source in [
        "(assert (forall ((x (_ BitVec 4))) (not (= (bvand x #x0) #x1))))",
        "(assert (forall ((x (_ BitVec 4))) (not (= (bvor x #xf) #x1))))",
        "(assert (forall ((x (_ BitVec 4))) (not (= (bvudiv x #x2) #x8))))",
        "(assert (forall ((x (_ BitVec 4))) (not (= (bvsdiv x #x2) #x8))))",
    ] {
        let (snapshot, lowering, _) = prepared(source);
        assert!(!refuted(&snapshot, &lowering));
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_eq!(answers, [crate::session::CheckStatus::Sat], "{source}");
    }
}

#[test]
fn projected_paths_do_not_reuse_nested_or_nonclosed_bounds() {
    let (snapshot, lowering, mut instances) = prepared(
        "(declare-const lo (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4)))
            (and (= (bvor (bvneg x) x) x)
                (= (bvor lo x x) x) (= x (bvand lo x x))
                (forall ((y (_ BitVec 4))) (= (bvor lo y) y)))))",
    );
    let sort = lowering.atoms[0].binders[0];
    let control = CheckControl::new(&CheckLimits::default());
    let bounds = instances
        .bit_bounds(&snapshot, &lowering.atoms[0].body, sort, &control)
        .unwrap();
    assert!(bounds.lower.is_empty());
    assert!(bounds.upper.is_empty());
}

#[test]
fn candidate_caps_duplicates_and_stops_preserve_the_check_control() {
    let mut source = String::from("(assert (forall ((x (_ BitVec 8))) (and");
    for value in 0..40 {
        source.push_str(&format!(" (not (= (bvand x #xff) (_ bv{value} 8)))"));
    }
    source.push_str(")))");
    let (mut snapshot, mut lowering, mut instances) = prepared(&source);
    assert!(
        lowering
            .sources
            .iter()
            .filter(|source| !source.skolem)
            .count()
            <= PROPOSALS_PER_ATOM
    );
    let before = lowering.sources.len();
    let control = CheckControl::new(&CheckLimits::default());
    instances
        .extend(
            &mut snapshot,
            &mut lowering,
            (&HashMap::new(), &HashMap::new()),
            LEMMAS,
            &control,
        )
        .unwrap();
    assert_eq!(lowering.sources.len(), before);
    instances.work = EVALUATION_NODES;
    assert!(instances
        .path_candidates(
            &mut snapshot,
            &lowering.atoms[0].body,
            lowering.atoms[0].binders[0],
            (&HashMap::new(), &HashMap::new()),
            &control
        )
        .unwrap()
        .is_empty());
    assert!(control.poll().is_ok());
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    token.cancel();
    assert!(matches!(
        instances.extend(
            &mut snapshot,
            &mut lowering,
            (&HashMap::new(), &HashMap::new()),
            LEMMAS,
            &stopped
        ),
        Err(Incomplete::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
}
