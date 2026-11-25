use super::*;
use crate::certify::bv_rewrite::Rule;
use crate::certify::bv_roots::Error;
use crate::check_control::{ResourceKind, StopReason};
use crate::engine::bv_compose::{compile_bv, ComposeError, ComposeLimits};
use crate::engine::bv_preprocess::{
    checked_arm,
    checked_rewrites::{self, Payload},
    checked_roots::View,
    compile_input, decide_after_preprocess, preprocess_with_limit, preprocess_with_passes,
    CheckedPasses, ALL_CHECKED_PASSES,
};
use crate::engine::encode::bv_terminal::{self, Fault, Outcome, Reason};
use crate::engine::ir::BvRootOccurrence;
use std::sync::Arc;

const REWRITE_WORK: usize = 100_000;

fn fixture(unsatisfiable: bool) -> BvProblem {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let four = fx.const_(4);
    let definition = fx.equal(x, four);
    let one = fx.const_(1);
    let sum = fx.add(x, one);
    let result = fx.const_(if unsatisfiable { 6 } else { 5 });
    let goal = fx.equal(sum, result);
    let atom = fx.ult(x, y);
    let guard = if unsatisfiable { fx.not(atom) } else { atom };
    let clause = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[guard, goal])
        .unwrap();
    let conjunction = fx.and(definition, atom);
    fx.finish(&[conjunction, clause])
}

fn prepared(original: &BvProblem) -> (BvProblem, SubstitutionRecord) {
    prepared_with_passes(original, ALL_CHECKED_PASSES)
}

fn prepared_with_passes(
    original: &BvProblem,
    passes: CheckedPasses,
) -> (BvProblem, SubstitutionRecord) {
    match preprocess_with_passes(original, &control(), REWRITE_WORK, passes).unwrap() {
        PreprocessOutcome::Transformed(target, record) => (target, record),
        PreprocessOutcome::Unsat => panic!("certify requires terminal UNSAT evidence"),
    }
}

fn checked_decision(
    original: &BvProblem,
    target: BvProblem,
    record: SubstitutionRecord,
    expected_unsat: bool,
) {
    compile_input(original, &target, &record, &control(), REWRITE_WORK).unwrap();
    let outcome = decide_after_preprocess(
        original,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
        PreprocessOutcome::Transformed(target, record),
    )
    .unwrap()
    .0;
    if let BvOutcome::Satisfiable(candidate) = &outcome {
        assert!(matches!(
            guard(original, candidate, &control()),
            GuardOutcome::Accepted
        ));
    }
    if expected_unsat {
        assert_eq!(outcome, BvOutcome::Unsatisfiable);
    } else {
        assert!(matches!(outcome, BvOutcome::Satisfiable(_)));
    }
}

#[test]
fn checked_substitution_only_preserves_original_sat_and_unsat() {
    for unsatisfiable in [false, true] {
        let original = fixture(unsatisfiable);
        let (target, record) = prepared_with_passes(
            &original,
            CheckedPasses {
                substitution: true,
                embedded: false,
            },
        );
        let payload = record.rewrites.as_ref().unwrap();
        assert_eq!(payload.substitution.len(), 1);
        assert!(payload.embedded.is_empty());
        assert_eq!(payload.flattened.roots().len(), 3);
        assert_eq!(payload.substituted.roots().len(), 2);
        assert_eq!(target.roots().len(), 2);
        assert_eq!(payload.augmented.nodes(), payload.substituted.nodes());
        assert_eq!(payload.augmented.roots(), payload.substituted.roots());
        checked_decision(&original, target, record, unsatisfiable);
    }
}

#[test]
fn checked_embedded_only_preserves_original_sat_and_unsat() {
    for unsatisfiable in [false, true] {
        let original = fixture(unsatisfiable);
        let (target, record) = prepared_with_passes(
            &original,
            CheckedPasses {
                substitution: false,
                embedded: true,
            },
        );
        let payload = record.rewrites.as_ref().unwrap();
        assert!(payload.substitution.is_empty());
        assert_eq!(payload.embedded.len(), 1);
        assert_eq!(payload.flattened.roots().len(), 3);
        assert_eq!(payload.substituted.roots().len(), 3);
        assert_eq!(target.roots().len(), 2);
        assert_eq!(
            payload.augmented.nodes().len(),
            payload.substituted.nodes().len() + 2
        );
        for value in [false, true] {
            assert!(payload.augmented.nodes().iter().any(|node| {
                node.kind == crate::engine::ir::IrKind::Ground(Operator::BoolConst(value))
            }));
        }
        checked_decision(&original, target, record, unsatisfiable);
    }
}

#[test]
fn substitution_only_checks_constant_root_cleanup_without_embedded_instances() {
    for unsatisfiable in [false, true] {
        let mut fx = Fx::new(&[("x", W)]);
        let x = fx.var("x");
        let four = fx.const_(4);
        let definition = fx.equal(x, four);
        let truth = fx.bconst(true);
        let falsity = fx.bconst(false);
        let roots = if unsatisfiable {
            vec![definition, truth, falsity]
        } else {
            vec![definition, truth]
        };
        let original = fx.finish(&roots);
        let (target, record) = prepared_with_passes(
            &original,
            CheckedPasses {
                substitution: true,
                embedded: false,
            },
        );
        let payload = record.rewrites.as_ref().unwrap();
        assert_eq!(payload.substitution.len(), 1);
        assert!(payload.embedded.is_empty());
        assert_eq!(target.roots().len(), usize::from(unsatisfiable));
        checked_decision(&original, target, record, unsatisfiable);
    }
}

#[test]
fn certify_default_uses_both_checked_rewrites() {
    for unsatisfiable in [false, true] {
        let original = fixture(unsatisfiable);
        let PreprocessOutcome::Transformed(target, record) =
            preprocess_with_limit(&original, &control(), REWRITE_WORK).unwrap()
        else {
            panic!("the default pass selection must produce checked roots");
        };
        let payload = record.rewrites.as_ref().unwrap();
        assert_eq!(payload.substitution.len(), 1);
        assert_eq!(payload.embedded.len(), 1);
        assert_eq!(record.steps.len(), 2);
        assert_eq!(payload.flattened.roots().len(), 3);
        assert_eq!(
            payload.augmented.nodes().len(),
            payload.substituted.nodes().len() + 2
        );
        assert_eq!(target.roots().len(), 1);
        checked_decision(&original, target, record, unsatisfiable);
    }
}

#[test]
fn substitution_only_still_checks_the_embedded_identity_stage() {
    let original = fixture(true);
    let (target, mut record) = prepared_with_passes(
        &original,
        CheckedPasses {
            substitution: true,
            embedded: false,
        },
    );
    compile_input(&original, &target, &record, &control(), REWRITE_WORK).unwrap();
    record.rewrites.as_mut().unwrap().embedded_image.swap(0, 1);
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), REWRITE_WORK),
        Err(ComposeError::RootNormalization(_))
    ));
}

#[test]
fn embedded_only_still_checks_the_substitution_identity_stage() {
    let original = fixture(true);
    let (target, mut record) = prepared_with_passes(
        &original,
        CheckedPasses {
            substitution: false,
            embedded: true,
        },
    );
    compile_input(&original, &target, &record, &control(), REWRITE_WORK).unwrap();
    record
        .rewrites
        .as_mut()
        .unwrap()
        .substitution_image
        .swap(0, 1);
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), REWRITE_WORK),
        Err(ComposeError::RootNormalization(_))
    ));
}

#[test]
fn checked_arm_names_select_the_requested_rewrite_instances() {
    for (name, substitution, embedded) in [
        ("flatten", 0, 0),
        ("substitution", 1, 0),
        ("embedded", 0, 1),
        ("all", 1, 1),
    ] {
        let original = fixture(false);
        let (target, record) = prepared_with_passes(&original, checked_arm(name).unwrap());
        let counts = record.rewrites.as_ref().map_or((0, 0), |payload| {
            (payload.substitution.len(), payload.embedded.len())
        });
        assert_eq!(counts, (substitution, embedded), "{name}");
        checked_decision(&original, target, record, false);
    }
    assert!(checked_arm("unknown").is_err());
}

fn rejected(edit: impl FnOnce(&mut Payload)) {
    let original = fixture(true);
    let (target, mut record) = prepared(&original);
    compile_input(&original, &target, &record, &control(), REWRITE_WORK).unwrap();
    edit(record.rewrites.as_mut().unwrap());
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), REWRITE_WORK),
        Err(ComposeError::RootNormalization(Error::InvalidRecord))
    ));
    let outcome = decide_after_preprocess(
        &original,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
        PreprocessOutcome::Transformed(target, record),
    )
    .unwrap()
    .0;
    assert!(matches!(
        outcome,
        BvOutcome::CertificateUnknown(Reason::Certificate(_))
    ));
}

#[test]
fn certify_applies_both_checked_rewrites_and_decides_original_sat_and_unsat() {
    for unsatisfiable in [false, true] {
        let original = fixture(unsatisfiable);
        let (target, record) = prepared(&original);
        let payload = record.rewrites.as_ref().unwrap();
        assert_eq!(payload.substitution.len(), 1);
        assert_eq!(payload.embedded.len(), 1);
        assert_eq!(payload.substitution[0].rule, Rule::Substitution);
        assert_eq!(payload.substitution[0].width, Some(W));
        assert_eq!(payload.embedded[0].rule, Rule::Embedded);
        assert_eq!(payload.embedded[0].value, Some(true));
        assert_eq!(payload.flattened.roots().len(), 3);
        assert_eq!(payload.substituted.roots().len(), 2);
        assert_eq!(target.roots().len(), 1);
        compile_input(&original, &target, &record, &control(), REWRITE_WORK).unwrap();
        checked_decision(&original, target, record, unsatisfiable);
    }
}

#[test]
fn substitution_wrong_width_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| payload.substitution[0].width = Some(W + 1));
}

#[test]
fn substitution_wrong_rule_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| payload.substitution[0].rule = Rule::Embedded);
}

#[test]
fn substitution_missing_premise_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| payload.substitution[0].premises.clear());
}

#[test]
fn embedded_missing_premise_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| payload.embedded[0].premises.clear());
}

#[test]
fn substitution_alien_guard_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| {
        Arc::make_mut(&mut payload.substitution[0].guard.roots)[2].ordinal += 100;
    });
}

#[test]
fn embedded_alien_guard_cannot_reach_search_or_publish_unsat() {
    rejected(|payload| {
        Arc::make_mut(&mut payload.embedded[0].guard.roots)[1].ordinal += 100;
    });
}

#[test]
fn stale_substitution_scope_is_reasoned_unknown_without_unsat() {
    rejected(|payload| payload.substitution[0].guard.epoch += 1);
}

#[test]
fn stale_embedded_scope_is_reasoned_unknown_without_unsat() {
    rejected(|payload| payload.embedded[0].guard.epoch += 1);
}

#[test]
fn rewrite_premise_from_another_original_root_is_rejected() {
    rejected(|payload| {
        let root = payload.substitution[0].guard.roots[2];
        payload.substitution[0].premises[0] = root;
    });
}

#[test]
fn rewrite_chain_cannot_reuse_another_original_in_the_same_epoch() {
    let original = fixture(true);
    let (target, record) = prepared(&original);
    let other = original
        .with_roots(
            vec![BvRootOccurrence {
                ordinal: 0,
                node: original.roots()[1].node,
            }],
            &control(),
        )
        .unwrap();
    assert_eq!(original.epoch(), other.epoch());
    let outcome = decide_after_preprocess(
        &other,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
        PreprocessOutcome::Transformed(target, record),
    )
    .unwrap()
    .0;
    assert!(matches!(
        outcome,
        BvOutcome::CertificateUnknown(Reason::Certificate(_))
    ));
}

#[test]
fn unfinished_rewrite_check_is_reasoned_unknown_without_unsat() {
    let original = fixture(true);
    let (target, record) = prepared(&original);
    let payload = record.rewrites.as_ref().unwrap();
    let root_limit = (1..REWRITE_WORK)
        .find(|&limit| {
            crate::certify::bv_roots::check(
                View(&original),
                View(&payload.flattened),
                &record.roots,
                &control(),
                limit,
            )
            .and_then(|accepted| {
                accepted.bind(View(&original), View(&payload.flattened), &control(), limit)
            })
            .is_ok()
        })
        .expect("the root check fits the fixture budget");
    assert!(matches!(
        checked_rewrites::check(payload, &target, &control(), root_limit),
        Err(Error::WorkLimit { .. })
    ));
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_nodes = root_limit;
    let (outcome, metrics) = decide_after_preprocess(
        &original,
        &budget(),
        &limits,
        &control(),
        PreprocessOutcome::Transformed(target, record),
    )
    .unwrap();
    assert_eq!(
        outcome,
        BvOutcome::Unknown(StopReason::ResourceExhausted(ResourceKind::Steps))
    );
    assert!(metrics.preprocess_check_ns > 0);
    assert!(metrics.decision_ns >= metrics.preprocess_check_ns);
}

#[test]
fn reconstruction_fallback_preserves_original_sat_model_and_rewrite_check_time() {
    let original = fixture(false);
    let (target, mut record) = prepared(&original);
    let x = record.rewrites.as_ref().unwrap().substitution[0].variable;
    let original_position = original
        .nodes()
        .iter()
        .position(|node| node.id == x)
        .unwrap();
    let one_position = target
        .nodes()
        .iter()
        .position(|node| node.constant.as_deref() == Some(&[true, false, false, false][..]))
        .unwrap();
    record.value_source[original_position] = one_position;
    compile_input(&original, &target, &record, &control(), REWRITE_WORK).unwrap();
    let (outcome, metrics) = decide_after_preprocess(
        &original,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control(),
        PreprocessOutcome::Transformed(target, record),
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("the original problem is satisfiable");
    };
    assert_eq!(
        candidate.nodes[original_position].bits,
        [false, false, true, false]
    );
    assert!(matches!(
        guard(&original, &candidate, &control()),
        GuardOutcome::Accepted
    ));
    assert!(metrics.preprocess_check_ns > 0);
    assert!(metrics.decision_ns >= metrics.preprocess_check_ns);
}

#[test]
fn checked_rewrites_transient_conflict_through_session_is_unknown_and_retry_recovers() {
    let original = fixture(true);
    let (target, record) = prepared(&original);
    let ctl = control();
    let input = compile_input(&original, &target, &record, &ctl, REWRITE_WORK).unwrap();
    let compiled = compile_bv(input, &budget(), &ctl).unwrap();
    let accepted = crate::certify::bitblast::check_bit_blast(&compiled.payload).unwrap();
    let failed = bv_terminal::solve_with_fault(
        &accepted,
        &compiled.payload,
        &[],
        &ctl,
        Fault::RejectTerminal,
        |_| {},
    );
    assert!(matches!(
        failed.outcome,
        Outcome::Unknown(Reason::Certificate(_))
    ));
    let retry =
        bv_terminal::solve_with_fault(&accepted, &compiled.payload, &[], &ctl, Fault::None, |_| {});
    assert_eq!(retry.outcome, Outcome::CheckedUnsat);
    assert_eq!(
        decide_preprocessed(&original, &budget(), &control()).unwrap(),
        BvOutcome::Unsatisfiable
    );
}

#[test]
fn post_check_lower_budget_preserves_timing_and_error_identity() {
    let original = fixture(false);
    let mut budget = budget();
    budget.max_vars = 0;
    let mut limits = ComposeLimits::for_budget(&budget);
    limits.max_nodes = REWRITE_WORK;
    let (result, metrics) = crate::engine::bv_preprocess::decide_preprocessed_profiled(
        &original,
        &budget,
        &limits,
        &control(),
    );
    assert!(matches!(result, Err(ComposeError::Lower(_))), "{result:?}");
    assert!(metrics.preprocess_check_ns > 0);
    assert!(metrics.decision_ns >= metrics.preprocess_check_ns);
    assert_eq!(
        crate::engine::bv_preprocess::decide_preprocessed_with_limits(
            &original,
            &budget,
            &limits,
            &control(),
        )
        .unwrap_err(),
        result.unwrap_err(),
    );
}
