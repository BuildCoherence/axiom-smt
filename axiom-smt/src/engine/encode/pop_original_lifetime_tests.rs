// Local definitions retire with their absent terms; current dependencies still refuse.
use super::*;
use crate::engine::encode::structural_capture::{CapturedTerm, IntroductionRecipe};
/// 20170829-Rodin/smt3232867547761696161.smt2 (SAT, no conflict).
const RODIN_SAT: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-fun circuit () Bool)(declare-fun grn () Bool)(declare-fun grn_SR () Bool)",
    "(declare-fun org () Bool)(declare-fun org_SR () Bool)(declare-fun prt () Bool)",
    "(declare-fun rd2 () Bool)(declare-fun red_MR () Bool)",
    "(assert circuit)(assert rd2)(assert red_MR)(assert (or grn_SR org_SR))",
    "(assert (not (= org (and prt grn))))",
);
/// 20170829-Rodin/smt2080745738819601301.smt2 (UNSAT, one conflict).
const RODIN_UNSAT: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-fun circuit () Bool)(declare-fun grn () Bool)(declare-fun org () Bool)",
    "(declare-fun rd1 () Bool)(declare-fun rd2 () Bool)",
    "(assert circuit)(assert rd2)(assert (not grn))",
    "(assert (=> org (and (not rd1) (not rd2))))",
    "(assert (=> rd1 (not rd2)))",
    "(assert (not (not org)))",
);

/// Every assertion inside one pushed scope,
/// first check inside, pop, second check outside.
fn shape_p(body: &str) -> String {
    format!("(push 1){body}(check-sat)(pop 1)(check-sat)")
}

fn pop_first_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    expected: Option<bool>,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    if let Some(satisfiable) = expected {
        assert!(
            matches!(answer, SolveResult::Sat) && satisfiable
                || matches!(answer, SolveResult::Unsat) && !satisfiable,
            "first check must match {satisfiable}, got {answer:?}"
        );
    }
    let true_lit = encoder.true_lit;
    RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
}

/// Obsolete local definitions are purged before replay for both real Rodin fixtures.
#[test]
fn checked_pop_local_definitions_of_retired_originals_refuse_reusably() {
    for (label, body, expected) in [
        ("smt3232867547761696161 (Sat)", RODIN_SAT, Some(true)),
        ("smt2080745738819601301 (Unsat)", RODIN_UNSAT, Some(false)),
    ] {
        let (mut session, first, control) = prepared_script(&shape_p(body));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = pop_first_owner(&first, &control, &dag, expected);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let mut fresh = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
        fresh.control = Some(&control);
        owner
            .preview_compatibility(&fresh, &second, &control)
            .unwrap_or_else(|error| panic!("{label} preview: {error:?}"));
        assert_eq!(
            owner.solver.stats().conflicts,
            if expected == Some(true) { 0 } else { 1 }
        );
        let mut retired = match crate::engine::encode::retained_continuation::continue_checked(
            owner, fresh, &second, &control,
        ) {
            Ok(retired) => retired,
            Err(_) => panic!("{label}: obsolete definitions must retire before replay"),
        };
        let activation = retired.activation().to_vec();
        assert_eq!(
            retired.owner_mut().solver.solve(&activation, &mut || false),
            SolveResult::Sat
        );
        assert!(!retired.owner().solver.certificate.failed.get());
    }
}

pub(super) fn protected_absent_original_refusal(assuming: bool, root: bool) {
    use crate::engine::encode::replay_plan::ReplayPlan;
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    use crate::engine::sat::certificate::AttachmentSink;
    let script = if root {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(assert (or p q))(push 1)(assert (f (and p q)))(check-sat)"
    } else {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(assert p)(push 1)(assert (f (and p q)))(check-sat)"
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = super::replay_plan_tests::checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        if assuming {
            "(pop 1)(check-sat-assuming (p))"
        } else {
            "(pop 1)(check-sat)"
        },
    );
    let absent = first
        .ir_id(first.term(first.assertions()[1].term).unwrap().arguments[0])
        .unwrap();
    assert!(second.ir_term(absent).is_none());
    let seed = owner
        .solver
        .preview_compatibility_seed(&second, &control, &[])
        .unwrap();
    let current_term = if root {
        second.term(second.assertions()[0].term).unwrap().arguments[0]
    } else {
        second.assertions()[0].term
    };
    let current = second.ir_id(current_term).unwrap();
    let record = owner.solver.certificate.structural_capture.introductions().iter()
        .position(|recipe| matches!(recipe, IntroductionRecipe::Atom { term, .. } if *term == CapturedTerm::Original(current))).unwrap();
    let original = owner.solver.certificate.structural_capture.introductions()[record].clone();
    if let IntroductionRecipe::Atom { term, .. } = &mut owner
        .solver
        .certificate
        .structural_capture
        .introductions_mut_for_test()[record]
    {
        *term = CapturedTerm::Original(absent);
    }
    let definition = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| match recipe {
            IntroductionRecipe::Definition {
                term: CapturedTerm::Original(id),
                ..
            }
            | IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(id),
                ..
            } if *id == absent => Some(index),
            _ => None,
        })
        .unwrap();
    assert!(matches!(
        &owner.solver.certificate.structural_capture.introductions()[definition],
        IntroductionRecipe::Definition { term: CapturedTerm::Original(id), .. }
        | IntroductionRecipe::DefaultEncoding { term: CapturedTerm::Original(id), .. } if *id == absent
    ));
    assert_eq!(
        crate::engine::encode::replay_plan::NeededRecords::close_for_test(
            &owner.solver.certificate.structural_capture,
            &second,
            &control,
            &[definition]
        )
        .unwrap_err(),
        RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
            ReplayIncompatibility::MissingRecipe
        ))
    );
    let storage = owner.solver.preview_readback_for_test();
    let steps_before = owner.solver.certificate.checker.emitted_step_count();
    super::retirement_continuation_tests::reset_observation();
    let mut sink = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    sink.control = Some(&control);
    let mut owner = match crate::engine::encode::retained_continuation::continue_checked(
        owner, sink, &second, &control,
    ) {
        Err(crate::engine::encode::retained_continuation::ContinuationRefusal::Reusable {
            owner,
            sink,
            reason,
        }) => {
            assert_eq!(reason, ReplayIncompatibility::MissingRecipe);
            assert_eq!(owner.solver.preview_readback_for_test(), storage);
            assert_eq!(
                owner.solver.certificate.checker.emitted_step_count(),
                steps_before
            );
            assert!(sink.compatibility_sink_unused());
            crate::engine::sat::transport::TRANSPORT_MOVES
                .with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
            *owner
        }
        _ => panic!("protected absent Original must refuse before consumption"),
    };
    owner
        .solver
        .certificate
        .structural_capture
        .introductions_mut_for_test()[record] = original;
    let (mut capture, mut solver) = super::replay_plan_tests::replay_pair(owner, &second, &control);
    if let IntroductionRecipe::Atom { term, .. } =
        &mut capture.graph_mut_for_test().introductions_mut_for_test()[record]
    {
        *term = CapturedTerm::Original(absent);
    }
    let capture_before = format!("{:?}", capture.graph().introductions());
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before: Vec<_> = census
        .planning_records()
        .map(|(source, emission, admin)| {
            (source, emission.artifact(), emission.raw().to_vec(), admin)
        })
        .collect();
    let steps = census.certificate().checker.emitted_step_count();
    assert!(matches!(
        ReplayPlan::build(&capture, &census),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    ));
    match ReplayPlan::obsolete_occurrences(
        capture.graph(),
        &second,
        &control,
        &seed.projection,
        &seed.survivors,
    ) {
        Ok(selected) => assert!(selected.is_empty()),
        Err(error) => assert_eq!(
            error,
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::MissingRecipe
            ))
        ),
    }
    let after: Vec<_> = census
        .planning_records()
        .map(|(source, emission, admin)| {
            (source, emission.artifact(), emission.raw().to_vec(), admin)
        })
        .collect();
    assert_eq!(after, before);
    assert_eq!(census.certificate().checker.emitted_step_count(), steps);
    drop(census);
    assert_eq!(
        format!("{:?}", capture.graph().introductions()),
        capture_before
    );
}

#[test]
fn retained_definition_needed_by_a_live_assertion_still_refuses_read_only() {
    protected_absent_original_refusal(false, false);
}
