use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{self, ComposeLimits};
use crate::query::{CancellationToken, CheckLimits, Logic, ProofMode, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;

const SAT: &str = "(assert (= x (bvmul a b))) (assert (= y x))
    (assert (= y (bvneg (bvmul (bvneg b) a)))) (assert (= a #x2)) (assert (= b #x3))";

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn session(text: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let mut reader = SExprReader::new("substitution.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        if let CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) =
            execute(&mut session, form, CheckLimits::default())
                .unwrap()
                .kind
        {
            session.set_logic(logic).unwrap();
        }
    }
    session
}

fn lower(session: &mut Session) -> BvProblem {
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    crate::engine::bv_query::lower(&snapshot, &control())
        .unwrap()
        .problem
}

fn problem(assertions: &str) -> BvProblem {
    problem_width(assertions, 4)
}

fn problem_width(assertions: &str, width: u32) -> BvProblem {
    let text = format!(
        "(declare-const a (_ BitVec {})) (declare-const b (_ BitVec {})) (declare-const x (_ BitVec {})) (declare-const y (_ BitVec {})) (declare-const z (_ BitVec {})) {assertions}",
        width, width, width, width, width
    );
    lower(&mut session(&text))
}

fn bv_lit(value: u32, width: u32) -> String {
    let digits = (width as usize).div_ceil(4);
    format!("#x{value:0digits$x}")
}

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: MAX_WORK,
    }
}

fn model(source: &BvProblem) -> Candidate {
    let budget = budget();
    bv_compose::propose_model(
        source,
        &budget,
        &ComposeLimits::for_budget(&budget),
        &control(),
    )
    .unwrap()
    .unwrap()
}

#[test]
fn complementary_slices_preserve_models_and_bind_refutations() {
    let control = control();
    let budget = AigBudget::CONTROLLED;
    let limits = ComposeLimits::for_budget(&budget);
    for (expected, unsat) in [("#xb", false), ("#xd", true)] {
        let source = problem(&format!(
            "(assert (= #b011 ((_ extract 2 0) x)))
             (assert (= ((_ extract 3 3) x) #b1))
             (assert (not (distinct x {expected})))"
        ));
        let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
        assert_eq!(checked.proof_words.len(), 1);
        assert_eq!(checked.problem().roots().len(), 3);
        let (outcome, _) = crate::engine::bv_preprocess::decide_preprocessed_certified_with_limits(
            &source, &budget, &limits, &control,
        )
        .unwrap();
        match outcome {
            CertifiedBvOutcome::Satisfiable(model) if !unsat => assert!(matches!(
                crate::engine::bv_preprocess::guard(&source, &model, &control),
                crate::engine::bv_preprocess::GuardOutcome::Accepted
            )),
            CertifiedBvOutcome::Unsatisfiable(receipt) if unsat => {
                assert!(receipt.matches(&source))
            }
            _ => panic!("wrong reconstructed word"),
        }
    }
}

#[test]
fn checker_requires_the_exact_two_asserted_slices() {
    let control = control();
    for (hi, low, valid) in [
        ("3 2", "(= ((_ extract 1 0) x) #b01)", true),
        ("3 2", "(= ((_ extract 1 0) x) #b10)", false),
        ("3 2", "(not (= ((_ extract 1 0) x) #b01))", false),
        ("2 1", "(= ((_ extract 1 0) x) #b01)", false),
    ] {
        let source = problem(&format!(
            "(assert (= ((_ extract {hi}) x) #b10))
             (assert {low})
             (assert (distinct x (concat #b10 #b01)))"
        ));
        let mut work = Work::new(&control, MAX_WORK);
        let positions = positions(&source, &mut work).unwrap();
        let last = &source.nodes()[positions[&source.roots()[2].node]];
        let pair = (last.arguments[0], last.arguments[1]);
        let mut redirects = FxHashMap::default();
        redirects.insert(pair.0, pair.1);
        let (target, image) = source
            .bounded_substitute(&redirects, &FxHashSet::default(), &mut work)
            .unwrap();
        let roots: Vec<_> = source
            .roots()
            .iter()
            .map(|r| Root {
                ordinal: r.ordinal,
                node: r.node,
            })
            .collect();
        let group = SubstitutionGroup {
            epoch: source.epoch(),
            roots: &roots,
            definitions: &[],
            word_redirects: &[pair],
            image: &image,
        };
        assert_eq!(
            bv_rewrite::check_substitution(
                View(&source),
                View(&target),
                &group,
                &control,
                MAX_WORK
            )
            .is_ok(),
            valid
        );
    }
}

#[test]
fn acyclic_definitions_in_both_orientations_restore_the_original_model() {
    let source = problem(SAT);
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert_eq!(checked.definitions, 4);
    assert!(checked.problem().nodes().len() < source.nodes().len());
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    assert!(checked.useful_fold(&folded, &control, MAX_WORK).unwrap());
    let candidate = model(folded.problem());
    let lifted = checked
        .finish(&folded, Some(candidate.clone()), &control, MAX_WORK)
        .unwrap()
        .unwrap();
    assert_eq!(lifted.nodes.len(), source.nodes().len());
    assert!(matches!(
        crate::engine::bv_preprocess::guard(&source, &lifted, &control),
        crate::engine::bv_preprocess::GuardOutcome::Accepted
    ));
    let (outcome, _, _) = checked
        .finish(
            &folded,
            (BvOutcome::Satisfiable(candidate), Metrics::default(), None),
            &control,
            MAX_WORK,
        )
        .unwrap();
    let BvOutcome::Satisfiable(lifted) = outcome else {
        panic!("valid lift must remain satisfiable");
    };
    assert_eq!(lifted.nodes.len(), source.nodes().len());
}

#[test]
fn product_free_definitions_are_checked_and_restore_original_models() {
    for text in ["(assert (= x y))", "(assert (= x (bvadd a b)))"] {
        let source = problem(text);
        let control = control();
        let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
        assert_eq!(checked.definitions, 1);
        assert!(checked.problem().roots().is_empty());
        let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
        let lifted = checked
            .finish(&folded, Some(model(folded.problem())), &control, MAX_WORK)
            .unwrap()
            .unwrap();
        assert!(matches!(
            crate::engine::bv_preprocess::guard(&source, &lifted, &control),
            crate::engine::bv_preprocess::GuardOutcome::Accepted
        ));
    }
}

#[test]
fn certified_wide_definitions_lift_models_and_bind_refutations_to_original_roots() {
    let control = control();
    let budget = AigBudget::CONTROLLED;
    let limits = ComposeLimits::for_budget(&budget);
    for unsat in [false, true] {
        let source = lower(&mut session(&format!(
            "(declare-const a (_ BitVec 256)) (declare-const x (_ BitVec 256))
             (declare-const y (_ BitVec 256))
             (assert (and (= x (bvadd a (_ bv1 256))) (= x y)))
             (assert (= a (_ bv7 256)))
             (assert {})",
            if unsat {
                "(not (= y (_ bv8 256)))"
            } else {
                "(= y (_ bv8 256))"
            },
        )));
        let (outcome, _) = crate::engine::bv_preprocess::decide_preprocessed_certified_with_limits(
            &source, &budget, &limits, &control,
        )
        .unwrap();
        match outcome {
            CertifiedBvOutcome::Satisfiable(candidate) if !unsat => {
                assert!(matches!(
                    crate::engine::bv_preprocess::guard(&source, &candidate, &control),
                    crate::engine::bv_preprocess::GuardOutcome::Accepted
                ));
            }
            CertifiedBvOutcome::Unsatisfiable(receipt) if unsat => {
                assert!(receipt.matches(&source));
                let foreign = source.with_roots(Vec::new(), &control).unwrap();
                assert!(!receipt.matches(&foreign));
            }
            _ => panic!("checked definitions must preserve the original answer"),
        }
    }
}

#[test]
fn preprocessing_cannot_rebind_a_foreign_terminal_receipt() {
    let foreign = problem("(assert (= x #x0)) (assert (= x #x1))");
    let control = control();
    let source = foreign
        .with_roots(vec![foreign.roots()[0]], &control)
        .unwrap();
    assert_eq!(source.epoch(), foreign.epoch());
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    let result =
        crate::engine::bv_preprocess::with_checked_roots(&source, &control, MAX_WORK, |_| {
            bv_compose::decide_bv_certified_with_limits(&foreign, &budget, &limits, &control)
        });
    assert!(matches!(result, Err(ComposeError::SourceChanged)));
}

#[cfg(feature = "certify")]
#[test]
fn preprocessed_refutation_keeps_terminal_veto_and_recovery() {
    let source = problem("(assert (= x a)) (assert (= a #x0)) (assert (not (= x #x0)))");
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    crate::engine::encode::set_certificate_fault("final-conflict");
    let decide = || {
        crate::engine::bv_preprocess::decide_preprocessed_certified_with_limits(
            &source,
            &budget,
            &limits,
            &control(),
        )
        .unwrap()
        .0
    };
    assert!(matches!(
        decide(),
        CertifiedBvOutcome::CertificateUnknown(_)
    ));
    let CertifiedBvOutcome::Unsatisfiable(receipt) = decide() else {
        panic!("a fresh accepted terminal must recover");
    };
    assert!(receipt.matches(&source));
}

#[test]
fn one_bit_aliases_retain_the_native_elimination_path() {
    let source = lower(&mut session(
        "(declare-const a (_ BitVec 1)) (declare-const b (_ BitVec 1)) (assert (= a b))",
    ));
    assert!(prepare(&source, &control(), MAX_WORK).unwrap().is_none());
    crate::engine::bv_preprocess::with_checked_roots(&source, &control(), MAX_WORK, |input| {
        assert_eq!(input, &source);
        Ok(())
    })
    .unwrap();
}

#[test]
fn unconditional_additive_redirects_reach_the_checked_terminal_without_definitions() {
    for (expression, rhs) in [
        ("(bvadd #x0 x)", "x"),
        ("(bvadd x (bvneg x))", "#x0"),
        ("(bvadd (bvadd a x) (bvmul #xf x))", "a"),
        ("(bvadd x (bvadd (bvmul x #xf) a))", "a"),
    ] {
        let source = problem(&format!("(assert (not (= {expression} {rhs})))"));
        let control = control();
        let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
        assert_eq!(checked.definitions, 0);
        assert!(!checked.proof_words.is_empty());
        crate::engine::bv_preprocess::with_checked_roots(&source, &control, MAX_WORK, |input| {
            assert!(input.nodes().len() < source.nodes().len());
            Ok(())
        })
        .unwrap();
    }
}

#[test]
fn modular_self_shift_equalities_fold_the_self_shifted_variable() {
    // X = X + Y forces Y = 0 (mod 2^width); the self-shift equation folds Y onto the zero literal.
    for width in [4u32, 8] {
        for assertions in [
            "(assert (= a (bvadd a b)))",
            "(assert (= a (bvadd b a)))",
            "(assert (= b (bvadd a b)))",
            "(assert (= x (bvadd x x)))",
        ] {
            let source = problem_width(
                &format!("{assertions} (assert (= z {}))", bv_lit(0, width)),
                width,
            );
            let control = control();
            let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
            assert!(checked.definitions >= 1, "width {width}: {assertions}");
            crate::engine::bv_preprocess::with_checked_roots(
                &source,
                &control,
                MAX_WORK,
                |input| {
                    assert!(input.nodes().len() < source.nodes().len());
                    Ok(())
                },
            )
            .unwrap();
        }
    }
}

#[test]
fn general_common_addend_equalities_fold_the_cancelled_variable() {
    // (a+b) = (c+d) with a matched common addend cancels: b = d (mod 2^width).
    // A one-bit constant left shift is derived as t + t.
    for width in [4u32, 8] {
        let shifted = format!("(assert (= (bvshl z {}) (bvadd z x)))", bv_lit(1, width));
        for assertions in [
            "(assert (= (bvadd a b) (bvadd a x)))",
            "(assert (= (bvadd a b) (bvadd x a)))",
            "(assert (= (bvadd b a) (bvadd a x)))",
            "(assert (= (bvadd b a) (bvadd x a)))",
            shifted.as_str(),
        ] {
            let source = problem_width(
                &format!("{assertions} (assert (= y {}))", bv_lit(1, width)),
                width,
            );
            let control = control();
            let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
            assert!(checked.definitions >= 1, "width {width}: {assertions}");
            crate::engine::bv_preprocess::with_checked_roots(
                &source,
                &control,
                MAX_WORK,
                |input| {
                    assert!(input.nodes().len() < source.nodes().len());
                    Ok(())
                },
            )
            .unwrap();
        }
    }
}

#[test]
fn shift_one_equalities_use_the_universal_addend_identity() {
    // shl(z, 1) = z + x is a common-addend equation through shl(z, 1) == z + z.
    let source = problem("(assert (= (bvshl z #x1) (bvadd z x)))");
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert!(checked.definitions >= 1);
    assert!(checked.proof_words.is_empty());
}

#[test]
fn modular_self_shift_equalities_without_zero_literal_fall_back() {
    // X = X + Y forces Y = 0 modulo 2^width regardless of the source vocabulary; the fold is valid algebra.
    // When the source contains no zero literal, the frozen source-node vocabulary lacks the required zero-RHS
    // node, so the producer cannot construct the target definition and correctly refuses this fold. The un-folded
    // route remains sound and unaffected.
    let source = problem("(assert (= a (bvadd a b)))");
    let control = control();
    assert!(prepare(&source, &control, MAX_WORK).unwrap().is_none());
}

#[test]
fn non_self_shift_equations_use_the_standard_path() {
    let source = problem("(assert (= x (bvadd a b)))");
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert!(checked.definitions >= 1);
    assert!(checked.proof_words.is_empty());
}

#[test]
fn modular_self_shift_preserves_satisfiable_answers() {
    // X = X + Y forces Y = 0, so the remaining assertion on X stays satisfiable.
    // The zero literal in the source lets the self-shift fold fire.
    for width in [4u32, 8] {
        let text = format!(
            "(declare-const a (_ BitVec {})) (declare-const b (_ BitVec {})) (declare-const z (_ BitVec {}))\n        (assert (= z {})) (assert (= a (bvadd a b))) (assert (not (= a {})))",
            width, width, width, bv_lit(0, width), bv_lit(0, width)
        );
        let mut session = session(&text);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            crate::session::CheckStatus::Sat,
            "width {width}"
        );
    }
}

#[test]
fn modular_self_shift_completes_inconsistent_assertions_to_unsat() {
    // X = X + Y forces Y = 0, contradicting Y = 1.
    // The zero literal in the source lets the self-shift fold fire.
    for width in [4u32, 8] {
        let text = format!(
            "(declare-const a (_ BitVec {})) (declare-const b (_ BitVec {})) (declare-const z (_ BitVec {}))\n        (assert (= z {})) (assert (= a (bvadd a b))) (assert (= b {}))",
            width, width, width, bv_lit(0, width), bv_lit(1, width)
        );
        let mut session = session(&text);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            crate::session::CheckStatus::Unsat,
            "width {width}"
        );
    }
}

#[test]
fn definitions_without_product_folds_still_reach_the_terminal() {
    let source = problem("(assert (= (bvmul a b) (bvmul b a)))");
    assert!(prepare(&source, &control(), MAX_WORK).unwrap().is_none());
    let source = problem("(assert (= x (bvmul a b))) (assert (not (= a b)))");
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    assert!(checked
        .problem()
        .nodes()
        .iter()
        .zip(folded.problem().nodes())
        .any(
            |(source, target)| source.kind == IrKind::Ground(Operator::Equal)
                && target.kind == IrKind::Ground(Operator::BoolConst(true))
        ));
    assert!(!checked.useful_fold(&folded, &control, MAX_WORK).unwrap());
    crate::engine::bv_preprocess::with_checked_roots(&source, &control, MAX_WORK, |input| {
        assert_eq!(input.roots().len(), 1);
        assert!(input.nodes().len() < source.nodes().len());
        Ok(())
    })
    .unwrap();
}

#[test]
fn a_surviving_reflexive_definition_does_not_block_substitution() {
    let source = problem(
        "(declare-const p Bool)
        (assert (= x (bvmul a b)))
        (assert (or p (= x (bvmul a b))))",
    );
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    assert!(!checked.useful_fold(&folded, &control, MAX_WORK).unwrap());
    crate::engine::bv_preprocess::with_checked_roots(&source, &control, MAX_WORK, |input| {
        assert_eq!(input.roots().len(), 1);
        assert!(input.nodes().len() < source.nodes().len());
        Ok(())
    })
    .unwrap();
}

#[test]
fn cycles_and_self_occurrence_refuse_without_exhausting_the_check() {
    for assertions in [
        "(assert (= x y)) (assert (= y x)) (assert (not (= x #x0)))",
        "(assert (= x (bvadd y #x1))) (assert (= y (bvsub x #x1)))",
        "(assert (= x (bvmul x x)))",
    ] {
        let source = problem(&format!(
            "{assertions} (assert (= (bvmul a b) (bvmul b a)))"
        ));
        let control = control();
        assert!(prepare(&source, &control, MAX_WORK).unwrap().is_none());
        assert!(control.poll().is_ok());
    }
}

#[test]
fn cyclic_definitions_preserve_independent_substitutions_and_original_answers() {
    for (cycle, cycle_unsat) in [
        ("(assert (= x (bvmul x x)))", false),
        ("(assert (= x y)) (assert (= y x))", false),
        (
            "(assert (= x (bvadd y #x1))) (assert (= y (bvsub x #x1)))",
            false,
        ),
        ("(assert (= x (bvadd x #x1)))", true),
    ] {
        for goal_unsat in [false, true] {
            let source = problem(&format!(
                "{cycle} (assert (= z (bvadd x #x1)))
                 (assert (= a (bvadd b #x1))) (assert (= b #x2))
                 (assert {})",
                if goal_unsat {
                    "(not (= a #x3))"
                } else {
                    "(= a #x3)"
                },
            ));
            let control = control();
            let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
            assert_eq!(checked.definitions, 2, "{cycle}");
            assert_eq!(checked.problem().roots().len(), source.roots().len() - 2);
            let budget = budget();
            let (outcome, _) =
                crate::engine::bv_preprocess::decide_preprocessed_certified_with_limits(
                    &source,
                    &budget,
                    &ComposeLimits::for_budget(&budget),
                    &control,
                )
                .unwrap();
            match outcome {
                CertifiedBvOutcome::Satisfiable(candidate) if !goal_unsat && !cycle_unsat => {
                    assert!(matches!(
                        crate::engine::bv_preprocess::guard(&source, &candidate, &control),
                        crate::engine::bv_preprocess::GuardOutcome::Accepted
                    ));
                }
                CertifiedBvOutcome::Unsatisfiable(receipt) if goal_unsat || cycle_unsat => {
                    assert!(receipt.matches(&source));
                }
                _ => panic!("cyclic definitions must retain the original answer: {cycle}"),
            }
            assert!(control.poll().is_ok());
        }
    }
}

#[test]
fn cyclic_definitions_preserve_unconditional_word_reductions() {
    let source = problem("(assert (= x (bvmul x x))) (assert (not (= (bvadd #x0 z) z)))");
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert_eq!(checked.definitions, 0);
    assert!(!checked.proof_words.is_empty());
    let budget = budget();
    let (outcome, _) = crate::engine::bv_preprocess::decide_preprocessed_certified_with_limits(
        &source,
        &budget,
        &ComposeLimits::for_budget(&budget),
        &control,
    )
    .unwrap();
    let CertifiedBvOutcome::Unsatisfiable(receipt) = outcome else {
        panic!("the unconditional identity must refute the original query");
    };
    assert!(receipt.matches(&source));
}

#[test]
fn filtering_a_cycle_does_not_authorize_dropping_its_assertion() {
    let source = problem(
        "(assert (= x (bvmul x x)))
         (assert (= a (bvadd b #x1))) (assert (= b #x2))",
    );
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert_eq!(checked.definitions, 2);
    let wrong = checked.target.with_roots(Vec::new(), &control).unwrap();
    let group = SubstitutionGroup {
        epoch: source.epoch(),
        roots: &checked.proof_roots,
        definitions: &checked.proof_steps,
        word_redirects: &checked.proof_words,
        image: &checked.image,
    };
    assert!(bv_rewrite::check_substitution(
        View(&source),
        View(&wrong),
        &group,
        &control,
        MAX_WORK,
    )
    .is_err());
}

#[test]
fn equal_epoch_and_contents_do_not_transfer_the_checked_source_binding() {
    let source = problem(SAT);
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let other = checked.problem().clone();
    assert_eq!(other.epoch(), checked.problem().epoch());
    let folded = algebra::fold(&other, &control, MAX_WORK).unwrap();
    assert_eq!(
        checked.useful_fold(&folded, &control, MAX_WORK),
        Err(Error::Invalid)
    );
    assert!(checked
        .finish(&folded, Some(model(folded.problem())), &control, MAX_WORK)
        .unwrap()
        .is_none());
}

#[test]
fn malformed_candidates_are_incomplete_in_both_callback_types() {
    let source = problem(SAT);
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    let valid = model(folded.problem());
    for fault in 0..6 {
        let mut candidate = valid.clone();
        let word = candidate
            .nodes
            .iter()
            .position(|node| node.width.is_some())
            .unwrap();
        match fault {
            0 => {
                candidate.nodes.pop();
            }
            1 => candidate.nodes[0].source = candidate.nodes[1].source,
            2 => candidate.nodes[word].width = Some(1),
            3 => {
                candidate.nodes[word].bits.pop();
            }
            4 => {
                candidate.nodes.push(candidate.nodes[0].clone());
            }
            5 => candidate = model(&source),
            _ => unreachable!(),
        }
        assert!(
            checked
                .finish(&folded, Some(candidate.clone()), &control, MAX_WORK)
                .unwrap()
                .is_none(),
            "fault {fault}"
        );
        assert!(
            matches!(
                checked
                    .finish(
                        &folded,
                        (BvOutcome::Satisfiable(candidate), Metrics::default(), None),
                        &control,
                        MAX_WORK,
                    )
                    .unwrap()
                    .0,
                BvOutcome::CertificateUnknown(Reason::Incomplete)
            ),
            "fault {fault}"
        );
    }
}

#[test]
fn malformed_image_positions_do_not_escape_as_model_artifact_errors() {
    let source = problem(SAT);
    let control = control();
    let mut checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    checked.image[0] = usize::MAX;
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    assert!(checked
        .finish(&folded, Some(model(folded.problem())), &control, MAX_WORK)
        .unwrap()
        .is_none());
}

#[test]
fn local_limits_and_allocation_refusals_leave_the_check_usable() {
    let source = problem(SAT);
    let control = control();
    assert!(prepare(&source, &control, 0).unwrap().is_none());
    let refused = crate::engine::sat::tests::refusing_allocations_from(1, || {
        prepare(&source, &control, MAX_WORK)
    });
    assert!(refused.unwrap().is_none());
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    let candidate = model(folded.problem());
    assert_eq!(checked.useful_fold(&folded, &control, 0), Err(Error::Limit));
    assert!(checked
        .finish(&folded, Some(candidate.clone()), &control, 0)
        .unwrap()
        .is_none());
    let refused = crate::engine::sat::tests::refusing_allocations_from(1, || {
        checked.finish(&folded, Some(candidate), &control, MAX_WORK)
    });
    assert!(refused.unwrap().is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn cancellation_is_preserved_by_preparation_and_lift() {
    let source = problem(SAT);
    let live = control();
    let checked = prepare(&source, &live, MAX_WORK).unwrap().unwrap();
    let folded = algebra::fold(checked.problem(), &live, MAX_WORK).unwrap();
    let candidate = model(folded.problem());
    let token = CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    token.cancel();
    assert!(matches!(
        prepare(&source, &stopped, MAX_WORK),
        Err(crate::check_control::StopReason::Cancelled)
    ));
    assert!(matches!(
        checked.finish(&folded, Some(candidate), &stopped, MAX_WORK),
        Err(ComposeError::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
}

#[test]
fn the_fold_scan_and_model_lift_use_their_reserved_allowances() {
    let source = problem(SAT);
    let control = control();
    let mut checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    checked.remaining_work = 0;
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    assert!(matches!(
        checked.useful_fold(&folded, &control, MAX_WORK),
        Err(Error::Limit)
    ));
    let mut checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    checked.lift_limit = 0;
    let folded = algebra::fold(checked.problem(), &control, MAX_WORK).unwrap();
    let candidate = model(folded.problem());
    assert!(checked
        .finish(&folded, Some(candidate), &control, MAX_WORK)
        .unwrap()
        .is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn a_product_limit_keeps_the_checked_substitution_target() {
    let mut text = String::from("(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4))");
    for depth in 0..=64 {
        text.push_str(&format!(
            "(declare-const x{depth} (_ BitVec 4)) (declare-const y{depth} (_ BitVec 4))"
        ));
        if depth == 0 {
            text.push_str("(assert (= x0 a)) (assert (= y0 b))");
        } else {
            let previous = depth - 1;
            text.push_str(&format!("(assert (= x{depth} (bvmul x{previous} x{previous}))) (assert (= y{depth} (bvmul y{previous} y{previous})))"));
        }
    }
    text.push_str("(assert (not (= x64 y64)))");
    let source = lower(&mut session(&text));
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    assert!(matches!(
        algebra::diagnostic_fold(checked.problem(), &control, MAX_WORK),
        Err(Error::Limit)
    ));
    crate::engine::bv_preprocess::with_checked_roots(&source, &control, MAX_WORK, |input| {
        assert_eq!(input, checked.problem());
        Ok(())
    })
    .unwrap();
    assert!(control.poll().is_ok());
}

#[test]
fn changed_same_width_image_is_refused_before_an_answer() {
    let source = problem(SAT);
    let control = control();
    let checked = prepare(&source, &control, MAX_WORK).unwrap().unwrap();
    let variable = checked.proof_steps[0].variable;
    let position = source
        .nodes()
        .iter()
        .position(|node| node.id == variable)
        .unwrap();
    let mapped = checked.image[position];
    let replacement = checked
        .target
        .nodes()
        .iter()
        .enumerate()
        .find(|(index, node)| {
            *index != mapped
                && node.width == source.nodes()[position].width
                && node.sort == source.nodes()[position].sort
        })
        .unwrap()
        .0;
    let mut image = checked.image.clone();
    image[position] = replacement;
    let group = SubstitutionGroup {
        epoch: source.epoch(),
        roots: &checked.proof_roots,
        definitions: &checked.proof_steps,
        word_redirects: &checked.proof_words,
        image: &image,
    };
    assert!(bv_rewrite::check_substitution(
        View(&source),
        View(&checked.target),
        &group,
        &control,
        MAX_WORK
    )
    .is_err());
}

#[test]
#[ignore = "requires BVALG2_INPUTS containing absolute source paths"]
#[allow(
    clippy::disallowed_methods,
    reason = "diagnostic timing outside solver measurements"
)]
fn substitution_target_diagnostics() {
    let inputs = std::env::var("BVALG2_INPUTS").unwrap();
    for path in inputs.lines().filter(|path| !path.is_empty()) {
        assert!(std::path::Path::new(path).is_absolute());
        let text = std::fs::read_to_string(path).unwrap();
        let original = lower(&mut session(&text));
        let control = control();
        let (roots, records) =
            crate::engine::bv_preprocess::normalize(&original, &control, MAX_WORK).unwrap();
        let source = original.with_roots(roots, &control).unwrap();
        let accepted = crate::certify::bv_roots::check(
            View(&original),
            View(&source),
            &records,
            &control,
            MAX_WORK,
        )
        .unwrap();
        accepted
            .bind(View(&original), View(&source), &control, MAX_WORK)
            .unwrap();
        let before = algebra::diagnostic_fold(&source, &control, MAX_WORK);
        let (folds_before, limit_before) = match before {
            Ok(folded) => (
                reachable_folds(
                    &source,
                    folded.problem(),
                    &mut Work::new(&control, MAX_WORK),
                )
                .unwrap(),
                false,
            ),
            Err(Error::Limit) => (0, true),
            Err(error) => panic!("D1 before substitution: {error:?}"),
        };
        let prepared = prepare(&source, &control, MAX_WORK).unwrap();
        let (producer_work, checker_work, checker_ns) = if let Some(checked) = prepared.as_ref() {
            let group = SubstitutionGroup {
                epoch: source.epoch(),
                roots: &checked.proof_roots,
                definitions: &checked.proof_steps,
                word_redirects: &checked.proof_words,
                image: &checked.image,
            };
            let started = std::time::Instant::now();
            let spent = bv_rewrite::diagnostic_substitution_work(
                View(&source),
                View(&checked.target),
                &group,
                &control,
                MAX_WORK,
            )
            .unwrap();
            (checked.producer_work, spent, started.elapsed().as_nanos())
        } else {
            (0, 0, 0)
        };
        let (definitions, folds_after, limit_after, useful, gate_work) = match prepared.as_ref() {
            Some(checked) => {
                match algebra::diagnostic_fold(checked.problem(), &control, MAX_WORK) {
                    Ok(folded) => {
                        let (useful, gate_work) =
                            checked.fold_work(&folded, &control, MAX_WORK).unwrap();
                        (
                            checked.definitions,
                            reachable_folds(
                                checked.problem(),
                                folded.problem(),
                                &mut Work::new(&control, MAX_WORK),
                            )
                            .unwrap(),
                            false,
                            useful,
                            gate_work,
                        )
                    }
                    Err(Error::Limit) => (checked.definitions, 0, true, false, 0),
                    Err(error) => panic!("D1 after substitution: {error:?}"),
                }
            }
            None => (0, 0, false, false, 0),
        };
        let producer_work = producer_work + gate_work;
        println!(
            "BVALG2 path={path:?} definitions={definitions} folds_s={folds_before} folds_d={folds_after} d1_limit_s={limit_before} d1_limit_d={limit_after} producer_work={producer_work} checker_work={checker_work} checker_ns={checker_ns} prepare_none={} useful={useful}",
            prepared.is_none()
        );
    }
}
