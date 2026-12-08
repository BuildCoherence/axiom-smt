use super::*;
use crate::engine::quantified::bit_vector::tests::run;

fn captured(source: &str) -> QuerySnapshot {
    let (mut session, _) = run(source);
    session.prepare_query(&[], CheckLimits::default()).unwrap()
}

fn extended(source: &str) -> (QuerySnapshot, Lowering, Instances) {
    let mut snapshot = captured(source);
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let mut instances = Instances::default();
    instances
        .extend_invertibility(
            &mut snapshot,
            &mut lowering,
            LEMMAS,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
    (snapshot, lowering, instances)
}

fn values(snapshot: &QuerySnapshot, tuple: &[Formula], target: u64) -> Vec<Integer> {
    let constants: HashMap<_, _> = snapshot
        .live_declarations()
        .filter_map(|(declaration, signature)| {
            let width = snapshot.bit_vector_width(signature.result)?;
            Some((declaration, Value::Word(Word::from_u64(width, target))))
        })
        .collect();
    tuple
        .iter()
        .map(|term| {
            let Some(Value::Word(word)) = closed_value(
                snapshot,
                term,
                &constants,
                &HashMap::new(),
                &CheckControl::new(&CheckLimits::default()),
                0,
            ) else {
                panic!("a proposed closed word must evaluate");
            };
            integer(&word)
        })
        .collect()
}

fn checked_ground<'a>(
    snapshot: &'a QuerySnapshot,
    lowering: &Lowering,
) -> (
    QuantifiedChecker<'a>,
    crate::certify::quantified::GroundQuery,
) {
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
    (checker, ground)
}

fn refuted(snapshot: &QuerySnapshot, lowering: &Lowering) -> bool {
    let control = CheckControl::new(&CheckLimits::default());
    let (mut checker, ground) = checked_ground(snapshot, lowering);
    checker.ground_bv_refuted(ground, &control).is_ok() && checker.finalize().is_ok()
}

#[test]
fn negative_quotient_inverses_keep_checked_ground_circuits_small() {
    for width in [32, 65] {
        let coefficient = (Integer::from(1) << width) - 2;
        let (mut snapshot, proposed, mut instances) = extended(&format!(
            "(declare-const t (_ BitVec {width}))
            (assert (= (bvadd t (_ bv0 {width})) t))
            (assert (forall ((x (_ BitVec {width})))
                (not (= (bvmul (_ bv{coefficient} {width}) x) t))))"
        ));
        let control = CheckControl::new(&CheckLimits::default());
        let tuple = &proposed.sources[0].tuple;
        let sort = proposed.atoms[0].binders[0];
        let mut pending = vec![&tuple[0]];
        let shifted = loop {
            let formula = pending.pop().unwrap();
            if let Formula::Ground {
                operator: Operator::BitVector(operation),
                arguments,
                ..
            } = formula
            {
                if snapshot.bit_vector_descriptor(*operation).unwrap().operator == Some(O::Lshr) {
                    break formula.copy_with(&control).unwrap();
                }
                pending.extend(arguments.iter());
            }
        };
        let quotient: Integer = Integer::from(1) << (width - 1);
        let factor = Instances::number(&mut snapshot, sort, Integer::from(&quotient - 1)).unwrap();
        let dense = instances
            .affine_apply(
                &mut snapshot,
                O::Multiply,
                sort,
                &shifted,
                &factor,
                &control,
            )
            .unwrap()
            .unwrap();
        for target in [0, 1, 2, 6, u64::MAX] {
            let target = if width < u64::BITS {
                target & ((1u64 << width) - 1)
            } else {
                target
            };
            let selected = values(&snapshot, tuple, target).remove(0);
            let reference =
                values(&snapshot, &[dense.copy_with(&control).unwrap()], target).remove(0);
            assert_eq!(reduced(selected - reference, &quotient), 0);
        }
        let clauses = |term: &Formula| {
            let mut lowering = Lowering::of_query(&snapshot).unwrap();
            lowering
                .instantiate_with(
                    AtomId(0),
                    &[term.copy_with(&control).unwrap()],
                    LEMMAS,
                    &control,
                )
                .unwrap();
            let (_, ground) = checked_ground(&snapshot, &lowering);
            let lowered = bv_query::lower(ground.snapshot(), &control).unwrap();
            bv_compose::compile_bv(&lowered.problem, &AigBudget::CONTROLLED, &control)
                .unwrap()
                .payload
                .clauses
                .len()
        };
        let compact = clauses(&tuple[0]);
        let reference = clauses(&dense);
        // The multiplier builds the product by the dense factor from its sparse negation, so the
        // compact inverse is held to no more than that product's circuit.
        assert!(compact <= reference, "{width}: {compact} / {reference}");
    }
}

#[test]
fn symbolic_preimages_refute_without_enumerating_word_values() {
    for width in [32, 65] {
        let snapshot = captured(&format!(
            "(declare-const t (_ BitVec {width}))
            (define-fun r () (_ BitVec {width}) (bvadd t (_ bv2 {width})))
            (assert (= (bvand r (_ bv1 {width})) (_ bv0 {width})))
            (assert (forall ((x (_ BitVec {width})) (y (_ BitVec {width})))
                (=> (= (bvadd (bvmul (_ bv2 {width}) x)
                              (bvmul (_ bv2 {width}) y)) r)
                    (= (bvmul (_ bv2 {width}) y) r))))"
        ));
        assert!(matches!(
            solve_inner(
                &snapshot,
                &CheckControl::new(&CheckLimits::default()),
                None,
                96,
                false,
            ),
            Ok(Outcome::Unsat(_))
        ));
    }
}

#[test]
fn word_preimages_combine_mantissa_witnesses_with_zero_shift_amounts() {
    for width in [32, 65] {
        let tag: Integer = Integer::from(1) << (width - 3);
        let mask = Integer::from(&tag - 1);
        let snapshot = captured(&format!(
            "(declare-const t (_ BitVec {width}))
            (define-fun m ((x (_ BitVec {width}))) (_ BitVec {width})
                (bvor (bvand x (_ bv{mask} {width})) (_ bv{tag} {width})))
            (assert (exists ((w (_ BitVec {width}))) (= (m w) t)))
            (assert (forall ((b (_ BitVec {width})) (delta (_ BitVec {width})) (a (_ BitVec {width})))
                (not (= (bvlshr (bvadd (m a) (bvlshr (m b) delta)) (_ bv1 {width})) t))))"
        ));
        assert!(matches!(
            solve_inner(
                &snapshot,
                &CheckControl::new(&CheckLimits::default()),
                None,
                96,
                false,
            ),
            Ok(Outcome::Unsat(_))
        ));
    }
}

#[test]
fn symbolic_preimages_are_local_to_each_push_pop_check() {
    let (_, answers) = run("(declare-const t (_ BitVec 8))
        (define-fun r () (_ BitVec 8) (bvadd t #x02))
        (check-sat)
        (push 1)
        (assert (= (bvand r #x01) #x00))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
            (=> (= (bvadd (bvmul #x02 x) (bvmul #x02 y)) r)
                (= (bvmul #x02 y) r))))
        (check-sat)
        (pop 1)
        (check-sat)
        (push 1)
        (assert (= t #x01))
        (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
            (=> (= (bvadd (bvmul #x02 x) (bvmul #x02 y)) r)
                (= (bvmul #x02 y) r))))
        (check-sat)
        (pop 1)
        (check-sat)");
    use crate::session::CheckStatus::{Sat, Unsat};
    assert_eq!(answers, [Sat, Unsat, Sat, Sat, Sat]);
}

#[test]
fn even_and_negative_coefficients_produce_checked_preimages_at_narrow_and_wide_widths() {
    for width in [4, 65] {
        for coefficient in [2, 6] {
            let source = format!(
                "(declare-const t (_ BitVec {width}))
                (assert (= (bvadd t (_ bv0 {width})) t))
                (assert (= t (_ bv6 {width})))
                (assert (forall ((x (_ BitVec {width})))
                    (not (= (bvmul (_ bv{coefficient} {width}) x) t))))"
            );
            let (snapshot, lowering, _) = extended(&source);
            assert!(!lowering.sources.is_empty());
            let modulus = Integer::from(1) << width;
            for source in &lowering.sources {
                let tuple = values(&snapshot, &source.tuple, 6);
                assert_eq!(
                    reduced(Integer::from(&tuple[0] * coefficient), &modulus),
                    6,
                    "coefficient {coefficient}, width {width}"
                );
            }
            assert!(refuted(&snapshot, &lowering));
        }
    }
    let (snapshot, lowering, _) = extended(
        "(declare-const t (_ BitVec 4))
        (assert (= (bvadd t #x0) t)) (assert (= t #x6))
        (assert (forall ((x (_ BitVec 4))) (not (= (bvneg (bvmul #x2 x)) t))))",
    );
    let mut proposed: Vec<_> = lowering
        .sources
        .iter()
        .map(|source| values(&snapshot, &source.tuple, 6).remove(0))
        .collect();
    proposed.sort();
    assert_eq!(proposed, [Integer::from(5), Integer::from(13)]);
    assert!(refuted(&snapshot, &lowering));
}

#[test]
fn kernel_representatives_differ_only_in_unconstrained_high_bits() {
    let (snapshot, lowering, instances) = extended(
        "(declare-const t (_ BitVec 4))
        (assert (= (bvadd t #x0) t))
        (assert (forall ((x (_ BitVec 4))) (not (= (bvmul #x6 x) t))))",
    );
    let mut proposed: Vec<_> = lowering
        .sources
        .iter()
        .map(|source| values(&snapshot, &source.tuple, 6).remove(0))
        .collect();
    proposed.sort();
    assert_eq!(proposed, [Integer::from(1), Integer::from(9)]);
    let sort = lowering.atoms[0].binders[0];
    assert!(instances.operations.contains_key(&(O::Lshr, sort)));
}

#[test]
fn insoluble_and_zero_coefficients_add_no_unjustified_refutation() {
    for coefficient in [0, 2, 6] {
        let source = format!(
            "(declare-const t (_ BitVec 4)) (assert (= t #x1))
            (assert (forall ((x (_ BitVec 4)))
                (not (= (bvmul (_ bv{coefficient} 4) x) t))))"
        );
        let (snapshot, lowering, _) = extended(&source);
        assert!(!refuted(&snapshot, &lowering));
        if coefficient == 0 {
            assert!(lowering.sources.is_empty());
        }
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_eq!(answers, [crate::session::CheckStatus::Sat]);
    }
    for coefficient in [0, 1] {
        let (_, lowering, _) = extended(&format!(
            "(assert (forall ((x (_ BitVec 1)))
                (not (= (bvmul (_ bv{coefficient} 1) x) #b0))))"
        ));
        assert!(lowering.sources.is_empty());
    }
}

#[test]
fn binder_order_and_nary_padding_survive_the_existing_instance_checker() {
    let (snapshot, lowering, _) = extended(
        "(assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvadd (bvmul #x2 x) (bvmul #x4 y) #x0) #x0))))",
    );
    assert_eq!(values(&snapshot, &lowering.sources[0].tuple, 0), [0, 0]);
    assert_eq!(values(&snapshot, &lowering.sources[1].tuple, 0), [0, 12]);
    assert!(refuted(&snapshot, &lowering));
    let (_, answers) = run("(assert (forall ((x (_ BitVec 4)) (y (_ BitVec 4)))
            (not (= (bvadd (bvmul #x2 x) (bvmul #x4 y) #x0) #x0))))
        (check-sat)");
    assert_eq!(answers, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn shared_closed_terms_and_repeated_extension_do_not_duplicate_instances() {
    let source = "(declare-const t (_ BitVec 4)) (assert (= t #x0))
        (assert (forall ((x (_ BitVec 4)))
            (not (= (bvadd (bvmul #x6 x) t t) (bvadd t #x6)))))";
    let (mut snapshot, mut lowering, mut instances) = extended(source);
    assert!(!lowering.sources.is_empty());
    assert!(refuted(&snapshot, &lowering));
    let count = lowering.sources.len();
    let work = instances.work;
    instances
        .extend_invertibility(
            &mut snapshot,
            &mut lowering,
            LEMMAS,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
    assert_eq!(lowering.sources.len(), count);
    assert_eq!(instances.work, work);
}

#[test]
fn mixed_sorts_and_missing_arithmetic_handles_leave_ordinary_instantiation_available() {
    for source in [
        "(assert (forall ((x (_ BitVec 4)) (y (_ BitVec 8)))
            (or (= y #x00) (not (= (bvmul #x2 x) #x0)))))",
        "(assert (forall ((x (_ BitVec 4))) (not (= (bvand x #x2) #x0))))",
    ] {
        let (snapshot, mut lowering, _) = extended(source);
        assert!(lowering.sources.is_empty());
        let tuple: Vec<_> = lowering.atoms[0]
            .binders
            .iter()
            .map(|sort| {
                let width = snapshot.bit_vector_width(*sort).unwrap();
                Value::Word(Word::from_u64(width, 0))
            })
            .collect();
        let mut snapshot = snapshot;
        let terms: Vec<_> = tuple
            .iter()
            .zip(lowering.atoms[0].binders.iter())
            .map(|(value, sort)| literal(&mut snapshot, *sort, value).unwrap())
            .collect();
        lowering.instantiate(AtomId(0), &terms, LEMMAS).unwrap();
        assert_eq!(lowering.sources.len(), 1);
    }
}

#[test]
fn invertibility_limits_and_cancellation_do_not_exhaust_the_shared_check() {
    let source = "(assert (forall ((x (_ BitVec 65)))
        (not (= (bvmul (_ bv2 65) x) (_ bv0 65)))))";
    let mut snapshot = captured(source);
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let mut instances = Instances {
        captured: true,
        work: EVALUATION_NODES - 1,
        ..Instances::default()
    };
    let control = CheckControl::new(&CheckLimits::default());
    instances
        .extend_invertibility(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    assert!(lowering.sources.is_empty());
    assert!(control.poll().is_ok());
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    token.cancel();
    assert!(matches!(
        instances.extend_invertibility(&mut snapshot, &mut lowering, LEMMAS, &stopped),
        Err(Incomplete::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
}

#[test]
fn lemma_caps_preserve_a_checked_committed_prefix() {
    let mut snapshot = captured(
        "(declare-const t (_ BitVec 4)) (assert (= (bvadd t #x0) t))
        (assert (= t #x6))
        (assert (forall ((x (_ BitVec 4))) (not (= (bvmul #x6 x) t))))",
    );
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering.limit_lemmas(1);
    let mut instances = Instances::default();
    assert!(matches!(
        instances.extend_invertibility(
            &mut snapshot,
            &mut lowering,
            1,
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(Incomplete::Budget | Incomplete::Lemmas)
    ));
    assert_eq!(lowering.sources.len(), 1);
    assert!(refuted(&snapshot, &lowering));
}

#[test]
fn proposal_caps_bound_a_large_atom_without_consuming_the_check_allowance() {
    let mut source = String::from(
        "(declare-const t (_ BitVec 8)) (assert (= (bvadd t #x00) t))
        (assert (forall ((x (_ BitVec 8))) (and",
    );
    for value in 0..40 {
        source.push_str(&format!(" (not (= (bvmul #x02 x) (_ bv{value} 8)))"));
    }
    source.push_str(")))");
    let (_, lowering, instances) = extended(&source);
    assert!(!lowering.sources.is_empty());
    assert!(lowering.sources.len() <= PROPOSALS_PER_ATOM);
    assert!(instances.work < EVALUATION_NODES);
}

#[test]
fn allocation_refusal_adds_no_instance_prefix() {
    let mut snapshot = captured("(assert (forall ((x (_ BitVec 4))) (not (= (bvmul #x2 x) #x0))))");
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let mut instances = Instances::default();
    let control = CheckControl::new(&CheckLimits::default());
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        instances.extend_invertibility(&mut snapshot, &mut lowering, LEMMAS, &control)
    });
    assert!(matches!(result, Err(Incomplete::Stopped(_))));
    assert!(lowering.sources.is_empty());
}
