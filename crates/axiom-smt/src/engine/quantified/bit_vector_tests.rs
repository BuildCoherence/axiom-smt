use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::CheckStatus;

pub(super) fn run(source: &str) -> (Session, Vec<CheckStatus>) {
    run_in_logic(source, Logic::Bv)
}

fn run_in_logic(source: &str, logic: Logic) -> (Session, Vec<CheckStatus>) {
    let mut session = private_session();
    session.set_logic(logic).unwrap();
    let mut reader = SExprReader::new("quantified-bit-vector");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut answers = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(check)) = outcome.kind {
            answers.push(session.check_prepared(check).unwrap());
        }
    }
    (session, answers)
}

#[test]
fn guarded_function_instances_keep_the_complete_premise() {
    for (extra, expected) in [
        ("true", CheckStatus::Unsat),
        ("(= z #x00)", CheckStatus::Sat),
    ] {
        let source = format!(
            "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))
             (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)) (z (_ BitVec 8)))
                (=> (and (= (bvadd x y) z) (= y x) (= x #x03) {extra})
                    (and (= (f z) #x07) (= (f #x06) #x08)))))
             (check-sat)"
        );
        let (mut session, answers) = run_in_logic(&source, Logic::UfBv);
        assert_eq!(answers, [expected]);
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let proof = samples::defined_refutation(
            &snapshot,
            &control.within_work(1 << 19),
            &control,
            LEMMAS,
            GROUND_QUERY_NODES,
        );
        if expected == CheckStatus::Unsat {
            assert!(proof.unwrap().refutes(&snapshot));
        } else {
            assert!(proof.is_none());
        }
    }
}

#[test]
fn shifted_average_accepts_only_targets_in_its_image() {
    for (range, expected) in [
        ("(bvult t #x40)", CheckStatus::Unsat),
        ("(= t #x80)", CheckStatus::Sat),
    ] {
        for binders in [
            "(d (_ BitVec 8)) (x (_ BitVec 8)) (y (_ BitVec 8))",
            "(x (_ BitVec 8)) (d (_ BitVec 8)) (y (_ BitVec 8))",
        ] {
            let source = format!(
                "(declare-const t (_ BitVec 8))
                 (assert (bvuge t #x20))
                 (assert {range})
                 (assert (not (exists ({binders})
                     (= (bvlshr (bvadd (bvlshr (bvor #x20 (bvand x #x1f)) d)
                                         (bvor #x20 (bvand y #x1f))) #x01) t))))
                 (check-sat)"
            );
            assert_eq!(run(&source).1, [expected], "{source}");
        }
    }
}

#[test]
fn adjacent_instances_preserve_guards_across_nested_binders() {
    for (guard, answer) in [
        ("(not (= x #x00))", CheckStatus::Unsat),
        ("(bvslt x #x7f)", CheckStatus::Sat),
        ("(and (= x #x01) (= y #x01))", CheckStatus::Sat),
    ] {
        let source = format!(
            "(assert (exists ((k (_ BitVec 8)))
            (forall ((x (_ BitVec 8))) (forall ((y (_ BitVec 8)))
                (=> (and {guard} (= (bvadd x #x01) y))
                    (bvslt (bvmul ((_ sign_extend 8) y) ((_ sign_extend 8) k))
                           (bvmul ((_ sign_extend 8) k) ((_ sign_extend 8) x))))))))
            (check-sat)"
        );
        assert_eq!(run(&source).1, [answer], "{source}");
    }
}

#[test]
fn signed_product_lower_bounds_respect_zero_and_the_sign_bit() {
    let prefix = "(declare-const s (_ BitVec 32))";
    for atom in [
        "(bvsle (bvmul x s) #x80000000)",
        "(bvsgt #x80000001 (bvmul s x))",
    ] {
        for (op, answer) in [("distinct", CheckStatus::Unsat), ("=", CheckStatus::Sat)] {
            let source = format!(
                "{prefix}(assert ({op} s #x00000000))
                (assert (not (exists ((x (_ BitVec 32))) {atom})))(check-sat)"
            );
            assert_eq!(run(&source).1, [answer], "{source}");
        }
    }
    let strict = format!(
        "{prefix}(assert (forall ((x (_ BitVec 32))) (bvsge (bvmul x s) #x80000000)))
        (check-sat)"
    );
    assert_eq!(run(&strict).1, [CheckStatus::Sat]);
}

#[test]
fn unsigned_quotients_use_the_same_divisor_and_total_zero_semantics() {
    let prefix = "(declare-const d (_ BitVec 32))";
    for (assertion, answer) in [
        (
            "(exists ((x (_ BitVec 32))) (bvugt (bvudiv x d) (bvudiv #xffffffff d)))",
            CheckStatus::Unsat,
        ),
        (
            "(and (= d #xffffffff) (exists ((x (_ BitVec 32)))
            (and (= x #xfffffffe) (= (bvudiv x d) #x00000000)
                (= (bvudiv #xffffffff d) #x00000001))))",
            CheckStatus::Sat,
        ),
        (
            "(and (= d #x00000000) (exists ((x (_ BitVec 32)))
            (bvugt (bvudiv x d) (bvudiv #xffffffff #x00000002))))",
            CheckStatus::Sat,
        ),
    ] {
        let source = format!("{prefix}(assert {assertion})(check-sat)");
        assert_eq!(run(&source).1, [answer], "{source}");
    }
}

#[test]
fn quantified_unsigned_remainder_preserves_the_zero_divisor_case() {
    for width in [32, 64] {
        let prefix = format!(
            "(declare-const d (_ BitVec {width}))
            (assert (exists ((x (_ BitVec {width}))) (bvuge (bvurem x d) d)))"
        );
        for (op, answer) in [("distinct", CheckStatus::Unsat), ("=", CheckStatus::Sat)] {
            let source = format!("{prefix}(assert ({op} d (_ bv0 {width})))(check-sat)");
            assert_eq!(run(&source).1, [answer], "{source}");
        }
    }
}

#[test]
fn whole_query_allowance_is_separate_from_each_checked_step() {
    let (mut session, _) = run("(declare-const c (_ BitVec 4))
        (assert (= c #x3))
        (assert (forall ((x (_ BitVec 4))) (not (= x c))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let small = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        solve_inner_with_ground_nodes(&snapshot, &small, None, LEMMAS, true, 1),
        Err(Incomplete::Originals)
    ));
    assert_eq!(small.poll(), Ok(()));
    assert!(matches!(
        solve_inner_with_ground_nodes(
            &snapshot,
            &CheckControl::new(&CheckLimits::default()),
            None,
            LEMMAS,
            true,
            GROUND_QUERY_NODES,
        ),
        Ok(Outcome::Unsat(_))
    ));
    let (_, answers) = run("(declare-const c (_ BitVec 4))(assert (= c #x3))
        (assert (forall ((x (_ BitVec 4))) (not (= x c))))(check-sat)");
    assert_eq!(answers, [CheckStatus::Unsat]);
}

#[test]
fn whole_query_allowance_accepts_many_individually_bounded_originals() {
    let (mut session, _) = run(&"(assert true)".repeat(9));
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = crate::query::quantified::QuantifiedFixtureBuilder::new(&seed).unwrap();
    let yes = builder
        .ground(Operator::BoolConst(true), seed.bool_sort(), &[])
        .unwrap();
    let wide = builder
        .ground(Operator::And, seed.bool_sort(), &vec![yes; 140_000])
        .unwrap();
    let no = builder
        .ground(Operator::BoolConst(false), seed.bool_sort(), &[])
        .unwrap();
    for (index, assertion) in seed.assertions().iter().enumerate() {
        builder
            .assertion(assertion.id, if index == 8 { no } else { wide })
            .unwrap();
    }
    let control = CheckControl::new(&CheckLimits::default());
    let snapshot = builder.finish(&control).unwrap();
    assert!(matches!(
        solve_inner(&snapshot, &control, None, LEMMAS, true),
        Ok(Outcome::Unsat(_))
    ));
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn whole_query_allowance_preserves_sat_and_cancellation() {
    let (mut session, _) = run("(declare-const c (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4))) (or (= x c) (distinct x c))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(
        solve_inner_with_ground_nodes(
            &snapshot,
            &CheckControl::new(&CheckLimits::default()),
            None,
            LEMMAS,
            true,
            GROUND_QUERY_NODES,
        ),
        Ok(Outcome::Candidate { .. })
    ));
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let limits = CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    };
    assert!(matches!(
        solve_inner_with_ground_nodes(
            &snapshot,
            &CheckControl::new(&limits),
            None,
            LEMMAS,
            true,
            GROUND_QUERY_NODES,
        ),
        Err(Incomplete::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
}

#[test]
fn pending_nested_witness_batches_are_solved_beyond_twelve_rounds() {
    for depth in [12, 13] {
        let source = format!(
            "(assert {}false{})(check-sat)",
            "(exists ((x (_ BitVec 1))) (and true ".repeat(depth),
            "))".repeat(depth),
        );
        let (_, answers) = run(&source);
        assert_eq!(answers, [CheckStatus::Unsat], "depth {depth}");
    }
}

#[test]
fn alternating_quantifiers_are_decided_by_recursive_counterexamples() {
    // Each refutation instantiates the middle universal at values a nested counterexample query
    // finds for the current outer witness; the model's middle witness is checked the same way.
    for source in [
        "(assert (exists ((x (_ BitVec 32))) (forall ((y (_ BitVec 32))) (exists ((z (_ BitVec 32)))
            (and (= (bvmul z #x00000003) (bvadd y x)) (bvult z #x00000005))))))(check-sat)",
        "(assert (exists ((x (_ BitVec 32))) (forall ((y (_ BitVec 32))) (exists ((z (_ BitVec 32)))
            (and (bvsgt (bvadd (bvmul x #x0000000b) (bvmul y #xffffffe9)) (bvmul z #x00000005))
                 (= (bvmul z #x00000002) (bvadd y #x00000007)))))))(check-sat)",
    ] {
        let (_, answers) = run(source);
        assert_eq!(answers, [CheckStatus::Unsat], "{source}");
    }
    let (_, answers) = run(
        "(assert (forall ((x (_ BitVec 32))) (exists ((y (_ BitVec 32))) (forall ((z (_ BitVec 32)))
            (or (bvult (bvadd (bvmul x #x00000005) y) #x00000064)
                (not (= (bvmul z #x00000002) (bvadd y #x00000001))))))))(check-sat)",
    );
    assert_eq!(answers, [CheckStatus::Sat]);
}

#[test]
fn an_atom_the_candidate_makes_false_need_not_hold() {
    // The trivial existentials are atoms whose value no root depends on in the direction the
    // candidate gives them. Requiring them to hold anyway proposed only instances already made,
    // and the refinement never reached the middle universal's refutation.
    let (_, answers) = run("(declare-const c (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32))) (and
            (exists ((y (_ BitVec 32))) (forall ((z (_ BitVec 32)))
                (bvsgt #x00000061 (bvadd (bvmul x #x0000003d) (bvmul z #xffffffa4)
                    (bvmul #x00000005 y) (bvmul #xffffffba c)))))
            (exists ((y (_ BitVec 32))) true)
            (exists ((y (_ BitVec 32)) (w (_ BitVec 32))) true))))(check-sat)");
    assert_eq!(answers, [CheckStatus::Unsat]);
}

#[test]
fn a_binder_the_counterexample_query_drops_takes_zero() {
    // The body never mentions `y`, so the counterexample query's model has no value for it.
    let (_, answers) = run(
        "(declare-const c (_ BitVec 32))
        (assert (exists ((x (_ BitVec 32))) (or
            (exists ((y (_ BitVec 32)) (z (_ BitVec 32)))
                (= #x0000000c (bvadd (bvmul #x0000003f x) (bvmul #x00000022 z) (bvmul #xffffffe9 c))))
            (= c #x00000001))))(check-sat)",
    );
    assert_eq!(answers, [CheckStatus::Sat]);
}

#[test]
fn the_lemma_ceiling_preserves_a_refuting_partial_batch() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 1))) false))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        solve_inner(&snapshot, &control, None, 2, true),
        Ok(Outcome::Unsat(_))
    ));
    assert!(matches!(
        solve_inner(&snapshot, &control, None, 1, true),
        Ok(Outcome::Unknown)
    ));
}

#[test]
fn the_initial_instance_batch_is_checked_at_the_lemma_ceiling() {
    let (mut session, _) =
        run("(assert (forall ((x (_ BitVec 1))) (and false (= x #b0) (= x #b1))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(
        solve_inner(
            &snapshot,
            &CheckControl::new(&CheckLimits::default()),
            None,
            1,
            true
        ),
        Ok(Outcome::Unsat(_))
    ));
}

#[test]
fn diagonal_source_instances_refute_uniform_binder_blocks_at_the_lemma_ceiling() {
    for source in [
        "(declare-const c (_ BitVec 32))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
                (not (and (= x c) (= y c)))))",
        "(declare-const c (_ BitVec 32))
            (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)) (z (_ BitVec 32)))
                (not (and (= x c) (= y c) (= z c)))))",
        "(declare-const c Bool)(assert c)
            (assert (forall ((x Bool) (y Bool)) (not (and (= x c) (= y c)))))",
    ] {
        let (mut session, _) = run(source);
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(
            matches!(
                solve_inner(
                    &snapshot,
                    &CheckControl::new(&CheckLimits::default()),
                    None,
                    1,
                    true
                ),
                Ok(Outcome::Unsat(_))
            ),
            "{source}"
        );
    }
}

#[test]
fn diagonal_blocks_share_a_sort_inventory_within_the_lemma_ceiling() {
    let (mut session, _) = run("(declare-const c (_ BitVec 32))
        (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (= (bvadd x y) (bvadd y x))))
        (assert (forall ((x (_ BitVec 32)) (y (_ BitVec 32)))
            (not (and (= x c) (= y c)))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(
        solve_inner(
            &snapshot,
            &CheckControl::new(&CheckLimits::default()),
            None,
            2,
            true
        ),
        Ok(Outcome::Unsat(_))
    ));
}

#[test]
fn mixed_sort_blocks_keep_counterexample_instantiation() {
    let (_, answers) = run("(declare-const c (_ BitVec 32))
        (assert (= c #x12345678))
        (assert (forall ((b Bool) (x (_ BitVec 32)))
            (not (and b (= x c)))))
        (check-sat)");
    assert_eq!(answers, [CheckStatus::Unsat]);
}

#[test]
fn diagonal_source_instances_preserve_satisfiable_and_mixed_sort_blocks() {
    for source in [
        "(declare-const c (_ BitVec 2))
            (assert (forall ((x (_ BitVec 2)) (y (_ BitVec 2)))
                (=> (= x c) (or (= y c) (distinct y c)))))",
        "(declare-const c Bool)(declare-const d (_ BitVec 2))
            (assert (forall ((x Bool) (y (_ BitVec 2)))
                (or (= x c) (not (= x c)) (= y d))))",
    ] {
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_eq!(answers, [CheckStatus::Sat], "{source}");
    }
}

#[test]
fn diagonal_mask_instances_have_a_checked_public_refutation() {
    let (_, answers) = run(
        "(declare-const lo (_ BitVec 32))(declare-const hi (_ BitVec 32))
        (assert (= (bvor (bvnot lo) hi) #xffffffff))
        (assert (not (exists ((x (_ BitVec 32)) (s (_ BitVec 32)))
            (and (= (bvand hi x) x) (= (bvor lo x) x) (bvuge s x)))))
        (check-sat)",
    );
    assert_eq!(answers, [CheckStatus::Unsat]);
}

#[test]
fn continued_witness_search_obeys_the_check_budget() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 1))) false))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    assert!(matches!(
        solve_inner(&snapshot, &CheckControl::new(&limits), None, LEMMAS, true),
        Err(Incomplete::Stopped(_))
    ));
}

#[test]
fn wide_models_are_checked_against_original_quantifiers() {
    for body in [
        "(forall ((x (_ BitVec 16))) (= x x))",
        "(forall ((x (_ BitVec 16)) (y (_ BitVec 13))) (or (= x x) (= y #b0000000000000)))",
        "(forall ((x (_ BitVec 16))) (or (= x x) (exists ((y (_ BitVec 16))) (= y x))))",
    ] {
        let (_, answers) = run(&format!("(assert {body})(check-sat)"));
        assert_eq!(answers, [CheckStatus::Sat], "{body}");
    }
}

#[test]
fn bounded_domains_and_nested_products_do_not_publish_false_sat() {
    for body in [
        "(forall ((x (_ BitVec 64))) (= x (_ bv0 64)))",
        "(forall ((x (_ BitVec 13))) (not (= x (_ bv8191 13))))",
        "(exists ((x (_ BitVec 4))) (forall ((y (_ BitVec 4))) (= (bvadd x y) #x0)))",
        "(forall ((x (_ BitVec 3))) (= (bvudiv x #b000) #b000))",
        "(forall ((x (_ BitVec 4))) (not (bvslt x #x0)))",
        "(forall ((x (_ BitVec 16))) (exists ((y (_ BitVec 16))) (or (= x #x0000) (= x #xffff))))",
    ] {
        let (_, answers) = run(&format!("(assert {body})(check-sat)"));
        assert_ne!(answers[0], CheckStatus::Sat, "{body}");
    }
}

#[test]
fn literal_value_identity_does_not_collapse_to_a_candidate_index() {
    let (_, answers) = run("(declare-const c (_ BitVec 2))(assert (= c #b01))
        (assert (forall ((x (_ BitVec 2))) (not (= x c))))(check-sat)");
    assert_ne!(answers[0], CheckStatus::Sat);
}

#[test]
fn quantified_witnesses_do_not_publish_false_unsat() {
    for source in [
        "(declare-const c (_ BitVec 2))(assert (= c #b01))
            (assert (exists ((y (_ BitVec 2))) (= y c)))",
        "(assert (forall ((x (_ BitVec 4))) (exists ((y (_ BitVec 4))) (= y (bvadd x #x1)))))",
        "(declare-const k0 (_ BitVec 4))(declare-const q0 Bool)(assert (= k0 #x0))
            (assert (exists ((x (_ BitVec 4))) (= x #x1)))",
    ] {
        let (_, answers) = run(&format!("{source}(check-sat)"));
        assert_ne!(answers[0], CheckStatus::Unsat, "{source}");
    }
}

#[test]
fn popping_quantified_bit_vectors_drops_all_search_state() {
    let (_, answers) = run("(declare-const c (_ BitVec 4))(push 1)
        (assert (forall ((x (_ BitVec 4))) (bvult x c)))(check-sat)(pop 1)
        (assert (= c #xF))(check-sat)");
    assert_eq!(answers[0], CheckStatus::Unsat);
    assert_eq!(answers[1], CheckStatus::Sat);
}

#[test]
fn a_bit_vector_refutation_expires_with_its_original_scope() {
    let (mut session, _) = run("(push 1)(assert (forall ((x (_ BitVec 4))) (bvult x #xF)))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let Outcome::Unsat(receipt) =
        solve(&snapshot, &CheckControl::new(&CheckLimits::default()), None)
    else {
        panic!("a checked refutation")
    };
    assert!(receipt.refutes(&snapshot));
    session.pop(1).unwrap();
    assert!(!receipt.refutes(&snapshot));
    let current = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(!receipt.refutes(&current));
}

#[test]
fn finite_validity_and_wide_existential_witnesses_are_decided() {
    for body in [
        "(forall ((x (_ BitVec 4))) (= x x))",
        "(exists ((x (_ BitVec 64))) (= x (_ bv18446744073709551615 64)))",
        "(not (forall ((x (_ BitVec 72))) (= x (_ bv0 72))))",
    ] {
        let (session, answers) = run(&format!("(assert {body})(check-sat)"));
        assert_eq!(answers[0], CheckStatus::Sat, "{body}");
        assert!(session.current_model_handle().is_some());
    }
}

#[test]
fn quantified_definitions_expand_with_typed_bv_operations_and_shifts() {
    let (session, answers) = run("(define-sort Word () (_ BitVec 2))
        (define-fun f ((a Word)) Word (bvadd a #b00 (_ bv0 2)))
        (define-fun q ((a Word)) Bool
            (let ((saved (f a))) (forall ((x Word))
                (exists ((y Word)) (= (bvsub y x) saved)))))
        (define-fun valid () Bool (forall ((x Word))
            (= ((_ extract 1 0) ((_ zero_extend 2) x)) (f x) x)))
        (define-fun gate ((a Bool) (b Bool) (c Bool)) Bool (=> a b c))
        (assert (gate false true false))
        (assert valid)(assert (forall ((x Word)) (q x)))
        (assert (= (f #b01) (_ bv1 2)))(check-sat)
        (push 1)(assert (not valid))(check-sat)(pop 1)(check-sat)");
    assert_eq!(
        answers,
        vec![CheckStatus::Sat, CheckStatus::Unsat, CheckStatus::Sat]
    );
    assert!(session.current_model_handle().is_some());
}

#[test]
fn a_definition_let_keeps_the_outer_value_under_its_quantifier() {
    let (_, answers) = run("(define-fun q ((a (_ BitVec 2))) Bool
        (let ((saved a)) (forall ((x (_ BitVec 2)))
            (=> (= x #b00) (= saved #b01)))))
        (assert (forall ((z (_ BitVec 2))) (=> (= z #b01) (q z))))(check-sat)");
    assert_eq!(answers, vec![CheckStatus::Sat]);
}

#[test]
fn substitution_extensions_keep_literal_bits_and_widths() {
    let (session, _) = run("(assert (forall ((x (_ BitVec 72))) (= x x)))");
    let mut session = session;
    let mut snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let original = snapshot.clone();
    let sort = snapshot
        .live_sorts()
        .find(|&(sort, _)| snapshot.bit_vector_width(sort) == Some(72))
        .unwrap()
        .0;
    let first = snapshot.extend_bit_vector_literal(sort, "1").unwrap();
    let second = snapshot
        .extend_bit_vector_literal(sort, "18446744073709551617")
        .unwrap();
    assert_ne!(first, second);
    assert!(snapshot.same_capture(&original));
    let Operator::BitVector(first_handle) = first else {
        unreachable!();
    };
    assert!(original.bit_vector_descriptor(first_handle).is_none());
    assert_eq!(
        first,
        snapshot.extend_bit_vector_literal(sort, "1").unwrap()
    );
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    for operator in [first, second] {
        lowering
            .instantiate(
                AtomId(0),
                &[Formula::Ground {
                    operator,
                    sort,
                    arguments: Box::new([]),
                }],
                10,
            )
            .unwrap();
    }
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in lowering.certificate(&snapshot).unwrap() {
        checker
            .step(
                step,
                &InstanceBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
    }
}

#[test]
fn substitution_refuses_a_four_bit_literal_labelled_as_eight_bits() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 8)))
        (= x ((_ zero_extend 4) #b0001))))");
    let term = session.bit_vector_literal("1", 4).unwrap();
    let operator = session.term(term).unwrap().operator;
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let sort = snapshot
        .live_sorts()
        .find(|&(sort, _)| snapshot.bit_vector_width(sort) == Some(8))
        .unwrap()
        .0;
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering
        .instantiate(
            AtomId(0),
            &[Formula::Ground {
                operator,
                sort,
                arguments: Box::new([]),
            }],
            10,
        )
        .unwrap();
    let mut steps = lowering.certificate(&snapshot).unwrap();
    let instance = steps.pop().unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(&snapshot);
    for step in steps {
        checker
            .step(step, &InstanceBudget::default(), &control)
            .unwrap();
    }
    assert!(checker
        .step(instance, &InstanceBudget::default(), &control)
        .is_err());
}

#[test]
fn a_skolem_cannot_be_shared_by_two_closed_atoms() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 4)))
        (exists ((y (_ BitVec 4))) (= y (bvadd x #x1)))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    lowering.skolemize_all(&control).unwrap();
    lowering.skolemize_all(&control).unwrap();
    let mut first: Option<crate::certify::quantified::ClaimNode> = None;
    let mut changed = false;
    let mut checker = QuantifiedChecker::new(&snapshot);
    for mut step in lowering.certificate(&snapshot).unwrap() {
        if let crate::certify::quantified::QuantifiedStep::SkolemLemma(claim) = &mut step {
            if let Some(first) = &first {
                claim.vector[0] = first.clone();
                changed = true;
                assert!(matches!(
                    checker.step(step, &InstanceBudget::default(), &control),
                    Err(crate::certify::quantified::Verdict::Refused(
                        crate::certify::quantified::Refusal::NotFresh { .. }
                    ))
                ));
                break;
            }
            first = Some(claim.vector[0].clone());
        }
        checker
            .step(step, &InstanceBudget::default(), &control)
            .unwrap();
    }
    assert!(changed);
}

#[test]
fn bijective_candidates_invert_without_accepting_an_open_other_operand() {
    use crate::term::BitVectorOperator as O;
    for width in 1..=4 {
        let mask = (1u64 << width) - 1;
        for target in 0..=mask {
            for other in 0..=mask {
                let t = Word::from_u64(width, target);
                let o = Word::from_u64(width, other);
                for (operator, position, expected) in [
                    (O::Add, 0, target.wrapping_sub(other) & mask),
                    (O::Subtract, 0, target.wrapping_add(other) & mask),
                    (O::Subtract, 1, other.wrapping_sub(target) & mask),
                    (O::XorBits, 0, target ^ other),
                ] {
                    assert_eq!(
                        inverse(operator, position, &t, Some(&o)),
                        Some(Word::from_u64(width, expected))
                    );
                }
                assert_eq!(
                    inverse(O::NotBits, 0, &t, None),
                    Some(Word::from_u64(width, mask ^ target))
                );
                assert!(inverse(O::Multiply, 0, &t, Some(&o)).is_none());
            }
        }
    }
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 4))) (= (bvadd x x) #x1)))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowering = Lowering::of_query(&snapshot).unwrap();
    assert!(inversions(
        &snapshot,
        &lowering.atoms[0],
        &HashMap::new(),
        &HashMap::new(),
        &CheckControl::new(&CheckLimits::default())
    )
    .unwrap()
    .is_empty());
}

#[test]
fn an_unchecked_native_unsat_is_unknown_and_the_next_check_recovers() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 4))) (bvult x #xF)))");
    crate::engine::encode::bv_terminal::plant_unchecked_unsat(true);
    let answer = session.check(&[], CheckLimits::default()).unwrap();
    let skipped = crate::engine::encode::bv_terminal::skipped_unsat();
    crate::engine::encode::bv_terminal::plant_unchecked_unsat(false);
    assert!(skipped);
    assert!(matches!(answer, CheckStatus::Unknown(_)));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

#[test]
fn false_originals_and_instances_never_authorize_bit_vector_unsat() {
    use crate::certify::quantified::{ClaimNode, QuantifiedStep};
    fn original(steps: &mut [QuantifiedStep]) -> bool {
        let Some(QuantifiedStep::Original(claim)) = steps.first_mut() else {
            return false;
        };
        let sort = match &claim.claimed {
            ClaimNode::Forall { body, .. } => match &**body {
                ClaimNode::Ground { sort, .. } => *sort,
                _ => return false,
            },
            _ => return false,
        };
        claim.claimed = ClaimNode::Ground {
            operator: Operator::BoolConst(false),
            sort,
            arguments: Box::new([]),
        };
        true
    }
    fn instance(steps: &mut [QuantifiedStep]) -> bool {
        for step in steps {
            if let QuantifiedStep::InstanceLemma(claim) = step {
                let ClaimNode::Ground { sort, .. } = &claim.clause else {
                    return false;
                };
                claim.clause = ClaimNode::Ground {
                    operator: Operator::BoolConst(false),
                    sort: *sort,
                    arguments: Box::new([]),
                };
                return true;
            }
        }
        false
    }
    let alterations: [AlterSteps; 2] = [|steps| original(steps), |steps| instance(steps)];
    for alter in alterations {
        let (mut session, _) = run("(assert (forall ((x (_ BitVec 4))) (bvult x #xF)))");
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            solve(
                &snapshot,
                &CheckControl::new(&CheckLimits::default()),
                Some(alter)
            ),
            Outcome::Unknown
        ));
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Unsat
        );
    }
}

/// `a + x != 0` for every 4-bit `x`, with no instance yet.
fn unit_offset() -> (Session, QuerySnapshot, Lowering) {
    let (mut session, _) = run("(declare-const a (_ BitVec 4))
        (assert (forall ((x (_ BitVec 4))) (not (= (bvadd a x) #x0))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let lowering = Lowering::of_query_controlled(&snapshot, &control).unwrap();
    (session, snapshot, lowering)
}

fn instantiate(snapshot: &mut QuerySnapshot, lowering: &mut Lowering, values: &[u32]) {
    let control = CheckControl::new(&CheckLimits::default());
    let sort = lowering.atoms[0].binders[0];
    for &value in values {
        let word = Word::try_from_int(4, Integer::from(value)).unwrap();
        let term = literal(snapshot, sort, &Value::Word(word)).unwrap();
        lowering
            .instantiate_with(AtomId(0), &[term], LEMMAS, &control)
            .unwrap();
    }
}

/// The ground query of the lemmas so far, with the checker whose stream holds it.
fn ground_round<'s>(
    snapshot: &'s QuerySnapshot,
    lowering: &Lowering,
) -> (QuantifiedChecker<'s>, GroundQuery) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(snapshot);
    let mut facts = Vec::new();
    for step in lowering
        .certificate_with(snapshot, 1 << 34, &control)
        .unwrap()
    {
        facts.extend(
            checker
                .step(step, &InstanceBudget::default(), &control)
                .unwrap(),
        );
    }
    let ground = checker
        .ground_query(&facts, &InstanceBudget::default(), &control)
        .unwrap();
    (checker, ground)
}

#[test]
fn kept_rounds_extend_one_search_and_agree_with_fresh_decisions() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_session, mut snapshot, mut lowering) = unit_offset();
    let mut rounds = GroundRounds::new(false, &control);
    instantiate(&mut snapshot, &mut lowering, &[1]);
    let (_, first) = ground_round(&snapshot, &lowering);
    let lowered = lower(first.snapshot(), &control).unwrap();
    let BvOutcome::Satisfiable(candidate) = rounds.decide(&first, &lowered, &control).unwrap()
    else {
        panic!("one instance is satisfiable");
    };
    assert!(matches!(
        decide_lowered(&lowered, &control).unwrap(),
        CertifiedBvOutcome::Satisfiable(_)
    ));
    let constants = decoded(first.snapshot(), &lowered, &candidate).unwrap();
    let a = first
        .declarations()
        .iter()
        .find_map(|(_, &mapped)| constants.get(&mapped))
        .unwrap();
    assert_ne!(
        a,
        &Value::Word(Word::try_from_int(4, Integer::from(15)).unwrap())
    );
    drop(first);
    instantiate(&mut snapshot, &mut lowering, &(0..16).collect::<Vec<_>>());
    let (mut checker, second) = ground_round(&snapshot, &lowering);
    let lowered = lower(second.snapshot(), &control).unwrap();
    assert!(matches!(
        rounds.decide(&second, &lowered, &control).unwrap(),
        BvOutcome::Unsatisfiable
    ));
    let (_, search) = rounds.kept.as_ref().unwrap();
    assert_eq!(search.appends.len(), 2);
    assert!(search.appends[1].nodes.len() < lowered.problem.nodes().len());
    assert!(checker.ground_bv_refuted(second, &control).is_ok());
}

#[test]
fn a_round_that_does_not_extend_the_kept_search_decides_fresh() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_session, mut snapshot, mut lowering) = unit_offset();
    instantiate(&mut snapshot, &mut lowering, &[1]);
    let (_, first) = ground_round(&snapshot, &lowering);
    let first_lowered = lower(first.snapshot(), &control).unwrap();
    instantiate(&mut snapshot, &mut lowering, &[2]);
    let (_, second) = ground_round(&snapshot, &lowering);
    let second_lowered = lower(second.snapshot(), &control).unwrap();
    let mut rounds = GroundRounds::new(false, &control);
    assert!(matches!(
        rounds.decide(&second, &second_lowered, &control).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
    assert!(matches!(
        rounds.decide(&first, &first_lowered, &control).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
    assert!(rounds.kept.is_none());
    assert!(!rounds.retry_fresh());
}

#[test]
fn a_stalled_kept_round_decides_fresh_once_and_the_next_round_is_kept_again() {
    let control = CheckControl::new(&CheckLimits::default());
    let (_session, mut snapshot, mut lowering) = unit_offset();
    let mut rounds = GroundRounds::new(false, &control);
    assert!(!rounds.retry_fresh());
    instantiate(&mut snapshot, &mut lowering, &[1]);
    let (_, first) = ground_round(&snapshot, &lowering);
    let lowered = lower(first.snapshot(), &control).unwrap();
    rounds.decide(&first, &lowered, &control).unwrap();
    assert!(rounds.retry_fresh());
    assert!(matches!(
        rounds.decide(&first, &lowered, &control).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
    assert_eq!(rounds.kept.as_ref().unwrap().1.appends.len(), 1);
    assert!(!rounds.retry_fresh());
    drop(first);
    instantiate(&mut snapshot, &mut lowering, &[2]);
    let (_, second) = ground_round(&snapshot, &lowering);
    let lowered = lower(second.snapshot(), &control).unwrap();
    rounds.decide(&second, &lowered, &control).unwrap();
    assert_eq!(rounds.kept.as_ref().unwrap().1.appends.len(), 2);
    assert!(rounds.retry_fresh());
}

/// A scrambled form of SMT-LIB `BV/2017-Preiner-scholl-smt08/model/model_5_14.smt2` (Scholl,
/// Disch, Pigorsch and Kupferschmid; translated by Preiner; CC BY 4.0). The kept search's third
/// model yields no new instance and fails symbolic validation; the fresh decision of that round
/// leads to `sat`.
#[test]
fn a_kept_round_without_new_instances_is_decided_fresh_before_unknown() {
    let (_, answers) = run(
        "(declare-fun x8 () (_ BitVec 32))(declare-fun x6 () (_ BitVec 32))
        (declare-fun x7 () Bool)(declare-fun x9 () Bool)(declare-fun x2 () Bool)
        (assert (forall ((x3 (_ BitVec 32))) (or (or (exists ((x1 (_ BitVec 32)))
        (let ((x4 (bvmul (bvneg (_ bv1 32)) (bvadd x6 (bvmul x1 (_ bv20 32)))))
        (x5 (not (bvsge (bvneg (_ bv20 32)) (bvmul (bvadd x8 (bvmul x1 (bvsdiv (_ bv1 32)
        (_ bv2 32)))) (bvneg (_ bv1 32))))))) (and (not (and (and (not (and x2 (not (and
        (not (bvsle x4 (bvneg (_ bv4100 32)))) x5)))) (not (and x9 (not (and (not (bvsge
        (bvneg (_ bv4500 32)) x4)) x5))))) (not (and (not (and (not (bvsge (bvneg (_ bv4910 32))
        x4)) x5)) x7)))) (and (bvsge x1 (_ bv0 32)) (bvsle x1 x3))))) (bvsgt (_ bv0 32) x3))
        (not (and (bvsge (_ bv0 32) (bvmul (bvadd (bvmul (bvsdiv (_ bv1 32) (_ bv2 32)) x3) x8)
        (_ bv1 32))) (not (bvsle (bvmul (_ bv1 32) (bvadd x6 (bvmul x3 (_ bv20 32))))
        (_ bv4820 32))))))))(check-sat)",
    );
    assert_eq!(answers, [CheckStatus::Sat]);
}

#[test]
fn native_solve_closed_generic_exists_forall_sat_and_native_false_not_sat() {
    let source_sat = "(assert (exists ((x (_ BitVec 32)))
        (forall ((y (_ BitVec 16))) (and (= x (_ bv1 32)) (= y y)))))";
    let (_, answers) = run(&format!("{source_sat}(check-sat)"));
    assert_eq!(answers, [CheckStatus::Sat], "{source_sat}");

    let source_false = "(assert (exists ((x (_ BitVec 1)))
        (forall ((y (_ BitVec 1))) (= x y))))";
    let (_, answers) = run(&format!("{source_false}(check-sat)"));
    assert_ne!(answers[0], CheckStatus::Sat, "{source_false}");
}

fn dag_asserts(roots: &[(&str, &str)], final_body: &str) -> String {
    let mut body = final_body.to_string();
    for i in (1..=24usize).rev() {
        let prev = i - 1;
        body = format!("(let ((s{i} (bvadd s{prev} s{prev}))) {body})");
    }
    let mut out = String::new();
    for &(a, b) in roots {
        out.push_str(&format!(
            "(assert (forall (({a} (_ BitVec 65)) ({b} (_ BitVec 65)))\n  (let ((s0 (bvxor {a} {b}))) {body})))\n"
        ));
    }
    out
}

fn dag_source(prelude: &str, roots: &[(&str, &str)], final_body: &str, tail: &str) -> String {
    let mut source = String::from("(declare-const c (_ BitVec 65))\n");
    source.push_str(prelude);
    source.push_str(&dag_asserts(roots, final_body));
    source.push_str(tail);
    source
}

const MAIN_BODY: &str = "(= (bvand s24 c) s24)";
const FALSE_BODY: &str = "(= (bvand s24 c) (_ bv1 65))";

#[test]
fn universal_shared_dag_checks_sat_publicly() {
    let (_, answers) = run(&dag_source("", &[("x", "y")], MAIN_BODY, "(check-sat)"));
    assert_eq!(answers, [CheckStatus::Sat]);
}

#[test]
fn false_assertion_stays_not_sat() {
    let (_, answers) = run(&dag_source("", &[("x", "y")], FALSE_BODY, "(check-sat)"));
    assert_ne!(
        answers[0],
        CheckStatus::Sat,
        "false assertion must remain NOTSAT"
    );
}

#[test]
fn false_bool_temporary_assumption_stays_not_sat() {
    let source = dag_source(
        "(declare-const tempBool Bool)\n(assert (not tempBool))\n",
        &[("x", "y")],
        MAIN_BODY,
        "(check-sat-assuming (tempBool))",
    );
    let (_, answers) = run(&source);
    assert_ne!(
        answers[0],
        CheckStatus::Sat,
        "false Bool temporary assumption must remain NOTSAT"
    );
}

#[test]
fn multiple_independent_universal_roots_check_sat_publicly() {
    let (_, answers) = run(&dag_source(
        "",
        &[("x", "y"), ("u", "v")],
        MAIN_BODY,
        "(check-sat)",
    ));
    assert_eq!(answers, [CheckStatus::Sat]);
}

#[test]
fn high_bit_fixed_global_stays_not_sat() {
    let (_, answers) = run(&dag_source(
        "(assert (= c (_ bv18446744073709551616 65)))\n",
        &[("x", "y")],
        MAIN_BODY,
        "(check-sat)",
    ));
    assert_ne!(
        answers[0],
        CheckStatus::Sat,
        "65-bit high-bit-fixed global must remain NOTSAT"
    );
}

const BINARY_WORD_FUNCTION: &str = "(declare-fun f ((_ BitVec 65) (_ BitVec 65)) (_ BitVec 65))\n";

#[test]
fn shared_universal_binary_function_model_is_sat() {
    let source = dag_source(
        BINARY_WORD_FUNCTION,
        &[("x", "y")],
        "(= (f s24 s24) c)",
        "(check-sat)",
    );
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn shared_universal_function_contradiction_stays_not_sat() {
    let prelude = format!("{BINARY_WORD_FUNCTION}(assert (= c (_ bv18446744073709551616 65)))\n");
    let source = dag_source(
        &prelude,
        &[("x", "y")],
        "(= (bvand (f s24 s24) c) (_ bv1 65))",
        "(check-sat)",
    );
    assert_ne!(run_in_logic(&source, Logic::UfBv).1[0], CheckStatus::Sat);
}

#[test]
fn shared_universal_function_false_assumption_stays_not_sat() {
    let prelude =
        format!("{BINARY_WORD_FUNCTION}(declare-const temporary Bool)(assert (not temporary))\n");
    let source = dag_source(
        &prelude,
        &[("x", "y")],
        "(= (f s24 s24) c)",
        "(check-sat-assuming (temporary))",
    );
    assert_ne!(run_in_logic(&source, Logic::UfBv).1[0], CheckStatus::Sat);
}

fn shared_mixed_function_root(body: &str) -> String {
    let mut body = body.to_string();
    for index in (1..=24usize).rev() {
        let previous = index - 1;
        body = format!("(let ((s{index} (bvadd s{previous} s{previous}))) {body})");
    }
    format!("(assert (forall ((b Bool) (k (_ BitVec 65))) (let ((s0 k)) {body})))\n")
}

#[test]
fn shared_universal_functions_preserve_independent_mixed_prefixes() {
    let prelude =
        format!("{BINARY_WORD_FUNCTION}(declare-fun g (Bool (_ BitVec 65)) (_ BitVec 65))\n");
    let mut source = dag_source(&prelude, &[("x", "y")], "(= (f s24 s24) c)", "");
    source.push_str(&shared_mixed_function_root("(= (g b s24) c)"));
    source.push_str("(check-sat)");
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn shared_universal_function_boolean_result_is_sat() {
    let mut source = String::from("(declare-fun g (Bool (_ BitVec 65)) Bool)\n");
    source.push_str(&shared_mixed_function_root("(g b s24)"));
    source.push_str("(check-sat)");
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn shared_universal_false_body_has_a_checked_sample_refutation() {
    let source = dag_source("", &[("x", "y")], FALSE_BODY, "(check-sat)");
    assert_eq!(run(&source).1, [CheckStatus::Unsat]);
}

#[test]
fn constant_function_templates_preserve_independent_scalar_values() {
    let prelude = format!(
        "{BINARY_WORD_FUNCTION}
         (declare-fun h (Bool (_ BitVec 65)) (_ BitVec 65))
         (declare-fun p (Bool (_ BitVec 65)) Bool)
         (declare-const hi (_ BitVec 65))
         (declare-const lo (_ BitVec 65))
         (assert (= hi (_ bv18446744073709551616 65)))
         (assert (= lo (_ bv7 65)))"
    );
    let mut source = dag_source(&prelude, &[("x", "y")], "(= (f s24 s24) hi)", "");
    source.push_str(&shared_mixed_function_root(
        "(and (= (h b s24) lo) (p b s24))",
    ));
    source.push_str("(check-sat)");
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn contradictory_constant_template_falls_back_to_a_function_table() {
    let prelude = format!(
        "{BINARY_WORD_FUNCTION}
         (assert (= (f (_ bv0 65) (_ bv0 65)) (_ bv0 65)))
         (assert (= (f (_ bv1 65) (_ bv1 65)) (_ bv1 65)))"
    );
    let source = dag_source(
        &prelude,
        &[("x", "y")],
        "(= (f s24 s24) (f s24 s24))",
        "(check-sat)",
    );
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn compact_universal_function_models_are_checked_without_owned_expansion() {
    let mut names = Vec::new();
    let mut sorts = Vec::new();
    let mut binders = Vec::new();
    for index in 0..64 {
        let name = format!("x{index}");
        let sort = if index == 63 { "(_ BitVec 8)" } else { "Bool" };
        binders.push(format!("({name} {sort})"));
        names.push(name);
        sorts.push(sort);
    }
    let source = format!(
        "(declare-fun f ({}) (_ BitVec 8))(assert (forall ({}) (= (f {}) #x01)))(check-sat)",
        sorts.join(" "),
        binders.join(" "),
        names.join(" "),
    );
    assert_eq!(run_in_logic(&source, Logic::UfBv).1, [CheckStatus::Sat]);
}

#[test]
fn stuck_rounds_leave_nested_quantifiers_free_in_counterexamples() {
    let (mut session, _) = run("(assert (forall ((x (_ BitVec 4))) (or (= x #x3)
        (exists ((y (_ BitVec 4))) (= (bvadd x y) #x0)))))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowering = Lowering::of_query(&snapshot).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let (constants, functions, witnesses) = (HashMap::new(), HashMap::new(), HashMap::new());
    let search = |atom, free_nested| {
        counterexample(
            &snapshot,
            &lowering,
            atom,
            &constants,
            &functions,
            &witnesses,
            free_nested,
            &control,
        )
    };
    let mut relaxed = 0;
    for index in 0..lowering.atoms.len() {
        let atom = AtomId(index as u32);
        match search(atom, false) {
            // The outer universal: refused with its nested quantifier, proposed with it free.
            Err(_) => {
                let tuple = search(atom, true).unwrap().unwrap();
                assert_ne!(tuple, [Value::Word(Word::from_u64(4, 3))]);
                relaxed += 1;
            }
            // Without nested quantifiers the relaxed search adds nothing.
            Ok(_) => assert_eq!(search(atom, true).unwrap(), None),
        }
    }
    assert_eq!(relaxed, 1);
}
