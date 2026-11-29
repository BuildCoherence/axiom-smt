use super::super::structural_capture::{
    CaptureStorage, CapturedAtom, IntroductionRecipe, PendingTransient, TransientLinkTarget,
};
use super::*;
use crate::check_control::{ResourceKind, StopReason};
use crate::engine::artifact::{ArtifactError, ArtifactId};
use crate::engine::retained::{ReplayIncompatibility, RetainedTables};
use crate::engine::sat::certificate::{AttachmentSink, ConsumptionSink, TransientStore};

const TCONFLICT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (distinct (f true) (f false)))(assert (= (f p) (f q)))(define-fun pt () Bool (= p true))(define-fun qf () Bool (= q false))(check-sat-assuming (pt qf))";
const DISTINCT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)";
fn sat_to_lits(raw: &[crate::engine::encode::SatLiteral]) -> Vec<Lit> {
    raw.iter()
        .map(|lit| Var(lit.variable).lit(!lit.positive))
        .collect()
}

fn same_set(a: &[Lit], b: &[Lit]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

struct Probe {
    result: SolveResult,
    capture_failure: Option<ReplayIncompatibility>,
    cert_failed: bool,
    stopped: Option<StopReason>,
    links: Vec<(ArtifactId, usize, crate::certify::AcceptedStepId, Vec<Lit>)>,
    pending: Vec<crate::certify::AcceptedStepId>,
    introductions: usize,
    transient: Vec<(crate::certify::TransientSite, Vec<Lit>)>,
    census: Option<Vec<(ArtifactId, Vec<Lit>)>>,
}

type RetainedEncoder<'a> =
    Encoder<'a, CheckingCertificate<'a, sat::certificate::NoLrat, RetainedTables>>;

fn retained_producer<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEncoder<'a> {
    checked_producer_with_retention::<RetainedTables>(snapshot, control, dag)
}

fn encode_to_search(encoder: &mut RetainedEncoder<'_>, control: &CheckControl) {
    encoder.encode(control).expect("real encode accepted");
    encoder.assert_symmetry_breaking();
    encoder
        .assert_implied_equalities()
        .expect("implied equalities admitted");
    encoder.bind_certificate_nodes();
}

fn solve_and_read<'a>(
    encoder: &mut RetainedEncoder<'a>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Probe {
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let result = encoder.solver.solve(&assumptions, &mut || false);
    let census: Option<Vec<(ArtifactId, Vec<Lit>)>> = {
        let cm = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .expect("current map bound");
        let transaction = cm.transaction().clone();
        encoder
            .solver
            .checked_census_for_test(snapshot, &transaction, control)
            .map(|mut census| {
                (0..census.len())
                    .map(|i| {
                        let occurrence = census.occurrence(i).unwrap();
                        let emission = census.emission(&occurrence).unwrap();
                        (emission.artifact(), emission.raw().to_vec())
                    })
                    .collect::<Vec<(ArtifactId, Vec<Lit>)>>()
            })
            .ok()
    };
    let cert = &encoder.solver.certificate;
    let cap = &cert.structural_capture;
    Probe {
        result,
        capture_failure: cap.failure(),
        cert_failed: cert.failed(),
        stopped: cert.stopped,
        links: cap
            .links()
            .iter()
            .map(|link| {
                let body = match &link.target {
                    TransientLinkTarget::Clause(body) => body.to_vec(),
                    TransientLinkTarget::RootUnit(unit) => vec![*unit],
                };
                (link.artifact, link.record, link.handle, body)
            })
            .collect(),
        pending: cap
            .pending_links()
            .iter()
            .map(|entry| entry.handle)
            .collect(),
        introductions: cap.introductions().len(),
        transient: cert
            .transient_raw()
            .iter()
            .map(|(site, raw, _)| (*site, sat_to_lits(raw)))
            .collect(),
        census,
    }
}

// The search-time records carry no introductions index until the epilogue appends the
// survivors; the unreleased ones never get one. The stored one is named by its link.
fn recipe_lits(recipe: &IntroductionRecipe) -> Option<Vec<Lit>> {
    let clause = match recipe {
        IntroductionRecipe::Theory(theory) => &theory.clause,
        IntroductionRecipe::TrustedLearned { clause, .. } => clause,
        _ => return None,
    };
    let mut lits = Vec::with_capacity(clause.len());
    for literal in clause.iter() {
        let CapturedAtom::SatVariable(variable) = literal.atom else {
            return None;
        };
        lits.push(variable.lit(!literal.positive));
    }
    Some(lits)
}

/// Plant one search-time pending entry, as a submission accepted but not yet stored: the
/// production seed path (`record` plus `record_transient_submission`) exists only while the
/// search runs, so a test that clears pending outside the search plants the window entry.
fn plant_pending(cap: &mut super::super::structural_capture::StructuralCapture, raw: Vec<Lit>) {
    let handle = cap.step_of_record(0).expect("record 0 maps to a step");
    let recipe = cap.introductions()[0].clone();
    cap.pending_links_mut_for_test().push(PendingTransient {
        handle,
        recipe,
        seq: u64::MAX,
        raw: Some(raw.into_boxed_slice()),
    });
}
fn genuine_theory_submission(
    certificate: &CheckingCertificate<sat::certificate::NoLrat, RetainedTables>,
) -> (
    crate::certify::TransientSite,
    crate::certify::SatClause,
    crate::certify::TheoryPayload,
) {
    let mut theory = certificate.transient_theory_payloads().iter();
    for (site, clause, is_theory) in certificate.transient_raw() {
        if *is_theory {
            let (payload_site, payload) = theory.next().expect("one payload per theory submission");
            assert_eq!(*payload_site, *site, "the payload history is out of order");
            return (*site, clause.clone().into_boxed_slice(), payload.clone());
        }
    }
    panic!("the check submitted no theory conflict");
}

#[test]
fn unstored_consumed_conflict_leaves_no_link_or_owned_copy() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);
    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert_eq!(probe.capture_failure, None, "no capture failure");
    assert!(!probe.cert_failed, "the certificate is not failed");

    // The producer's submission is 0; the selector guards appended to the conflict keep its
    // second check, submission 1.
    let conflict_body = probe.transient[1].1.clone();

    assert_eq!(
        probe.transient[1].0,
        crate::certify::TransientSite::TheoryConflict,
        "the consumed conflict is not a TheoryConflict submission today"
    );
    assert!(
        probe
            .links
            .iter()
            .all(|(_, _, _, body)| !same_set(body, &conflict_body)),
        "the consumed conflict is linked: {:?}",
        probe.links
    );
    let introductions = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    assert!(
        introductions
            .iter()
            .filter_map(recipe_lits)
            .all(|body| !same_set(&body, &conflict_body)),
        "the dropped conflict keeps a record: {introductions:?}"
    );
    let census = probe
        .census
        .as_ref()
        .expect("the census reads on this check-sat-assuming script");
    assert!(
        census.iter().all(|(_, raw)| !same_set(raw, &conflict_body)),
        "a consumed conflict body was stored: {census:?}"
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check: {:?}",
        probe.pending
    );
}

#[test]
fn unstored_terminal_conflict_leaves_no_link() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert_eq!(
        probe.transient[4].0,
        crate::certify::TransientSite::TerminalConflict,
        "the final submission is not a TerminalConflict today"
    );
    // The terminal conflict is never stored, so it links nothing: only the learned store
    // produces a link. (Its body equals the learned body here, so the check is by link
    // count and the learned body, not by body inequality.)
    assert_eq!(
        probe.links.len(),
        1,
        "links differ from today's: {:?}",
        probe.links
    );
    let learned_body = probe.transient[2].1.clone();
    assert!(
        same_set(&probe.links[0].3, &learned_body),
        "the only link is not the learned clause's body: {:?}",
        probe.links
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check: {:?}",
        probe.pending
    );
}

#[test]
fn unstored_assumption_analysis_leaves_no_link() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert_eq!(
        probe.transient[3].0,
        crate::certify::TransientSite::AssumptionAnalysis,
        "submission 3 is not an AssumptionAnalysis today"
    );
    // The assumption analysis is never stored, so it links nothing: only the learned store
    // produces a link. (Its body equals the learned body here, so the check is by link
    // count, not by body inequality.)
    assert_eq!(
        probe.links.len(),
        1,
        "links differ from today's: {:?}",
        probe.links
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check: {:?}",
        probe.pending
    );
}

#[test]
fn stale_conflict_records_dropped_at_the_next_store() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    let learned_body = probe.transient[2].1.clone();
    for i in 0..2 {
        let body = probe.transient[i].1.clone();

        assert!(
            !same_set(&body, &learned_body),
            "the stale test needs a body difference at submission {i}"
        );
        assert!(
            probe.links.iter().all(|link| !same_set(&link.3, &body)),
            "stale submission {i} was linked: {:?}",
            probe.links
        );
    }
    assert_eq!(
        probe
            .links
            .iter()
            .filter(|link| same_set(&link.3, &learned_body))
            .count(),
        1,
        "the learned body must be linked exactly once: {:?}",
        probe.links
    );
    assert_eq!(
        probe.links[0].3, learned_body,
        "the store linked a different body than stored"
    );
    let cap = &encoder.solver.certificate.structural_capture;
    assert!(
        cap.never_stored_submissions() >= 2,
        "the stale submissions were not counted dropped: never_stored={}",
        cap.never_stored_submissions()
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check: {:?}",
        probe.pending
    );
}

#[test]
fn solve_start_clears_pending_before_the_search() {
    let _recording = super::super::enable_history_recording();
    // The body the real check stores.
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);
    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    let stored_body = probe.links[0].3.clone();

    // A pending entry left before the search is cleared at the start of solve, so the store
    // links only the genuine learned record.
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let seed_handle = {
        let cap = &mut encoder.solver.certificate.structural_capture;
        assert!(
            !cap.introductions().is_empty(),
            "encode recorded no introductions; the seed has no handle"
        );
        plant_pending(cap, stored_body.clone());
        cap.step_of_record(0).expect("record 0 maps to a step")
    };
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert_eq!(
        probe.links[0].3, stored_body,
        "the store stored a different body than the first run"
    );
    assert!(
        probe.links.iter().all(|link| link.2 != seed_handle),
        "the store linked the pre-search pending entry: {:?}",
        probe.links
    );
    let learned_body = probe.transient[2].1.clone();
    assert_eq!(
        probe
            .links
            .iter()
            .filter(|link| same_set(&link.3, &learned_body))
            .count(),
        1,
        "the genuine record is not linked exactly once: {:?}",
        probe.links
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check: {:?}",
        probe.pending
    );
}

#[test]
fn injected_rejection_clears_pending_and_aborts_the_check() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    encoder.solver.certificate.transient_mode =
        TransientMode::Reject(crate::certify::TransientSite::LearnedClause);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);
    assert!(probe.cert_failed, "the certificate is not failed");
    assert_eq!(
        probe.capture_failure, None,
        "the capture was rejected on the reject path: {:?}",
        probe.capture_failure
    );
    assert!(
        probe.stopped.is_none(),
        "the reject path records a stop: {:?}",
        probe.stopped
    );
    assert!(
        matches!(probe.result, SolveResult::Unknown),
        "the search did not return: {:?}",
        probe.result
    );
    assert_eq!(
        probe.transient.len(),
        3,
        "the recorded submissions differ from today's"
    );
    assert!(
        probe.links.is_empty(),
        "a pre-rejection store was linked: {:?}",
        probe.links
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the rejection: {:?}",
        probe.pending
    );
}

#[test]
fn real_rejection_clears_pending_outside_the_search() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert!(
        probe.pending.is_empty(),
        "the check ends with pending: {:?}",
        probe.pending
    );

    let (site, clause, payload) = genuine_theory_submission(&encoder.solver.certificate);
    let accepted = encoder
        .solver
        .certificate
        .check_transient(crate::certify::TransientEvidence {
            site,
            clause: clause.clone(),
            payload: crate::certify::TransientPayload::Theory(Some(payload.clone())),
        });

    assert_eq!(
        accepted,
        Ok(()),
        "the genuine resubmission was refused: {accepted:?}"
    );
    let pending = encoder
        .solver
        .certificate
        .structural_capture
        .pending_links();

    assert_eq!(
        pending.len(),
        1,
        "the accepted resubmission left no pending record: {pending:?}"
    );
    let crate::certify::TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
    assert!(
        literals.len() >= 2,
        "the witness has too few literals to mutate: {literals:?}"
    );
    let changed = crate::certify::TheoryPayload::QfUfOrderedConflict {
        literals: literals[..literals.len() - 1].into(),
        steps,
    };
    let result = encoder
        .solver
        .certificate
        .check_transient(crate::certify::TransientEvidence {
            site,
            clause,
            payload: crate::certify::TransientPayload::Theory(Some(changed)),
        });

    assert_eq!(
        result,
        Err(crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidQfUfWitness
        )),
        "the checker did not refuse the mutated payload as today's"
    );
    let cert = &encoder.solver.certificate;

    assert!(cert.failed(), "the certificate is not failed");
    assert_eq!(
        cert.failure,
        Some(crate::certify::CertificateOutcome::Rejected(
            crate::certify::CertificateError::InvalidQfUfWitness
        )),
    );
    let pending = cert.structural_capture.pending_links();

    assert!(
        pending.is_empty(),
        "pending survives the real rejection: {pending:?}"
    );
}

#[test]
fn recorded_stop_clears_pending() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(DISTINCT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let stopped = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert_eq!(control.exhaust(ResourceKind::Steps), Err(stopped));
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(
        probe.stopped,
        Some(stopped),
        "the stop is not recorded as today's reason"
    );
    assert!(
        probe.cert_failed,
        "a stopped check does not fail the certificate"
    );
    assert!(
        matches!(probe.result, SolveResult::Unknown),
        "the search did not return: {:?}",
        probe.result
    );
    assert_eq!(
        probe.transient.len(),
        1,
        "the accepted-before-stop submissions differ from today's"
    );
    assert!(
        probe.links.is_empty(),
        "a pre-stop store was linked: {:?}",
        probe.links
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives a stopped check: {:?}",
        probe.pending
    );
}

#[test]
fn stop_on_transient_submission_records_the_stop() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(probe.result, SolveResult::Unsat, "the check completes");
    assert!(
        probe.pending.is_empty(),
        "the check ends with pending: {:?}",
        probe.pending
    );

    let (site, clause, payload) = genuine_theory_submission(&encoder.solver.certificate);
    let accepted = encoder
        .solver
        .certificate
        .check_transient(crate::certify::TransientEvidence {
            site,
            clause: clause.clone(),
            payload: crate::certify::TransientPayload::Theory(Some(payload.clone())),
        });

    assert_eq!(
        accepted,
        Ok(()),
        "the genuine resubmission was refused: {accepted:?}"
    );
    let pending = encoder
        .solver
        .certificate
        .structural_capture
        .pending_links();

    assert_eq!(
        pending.len(),
        1,
        "the accepted resubmission left no pending record: {pending:?}"
    );

    let stopped = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert_eq!(
        control.exhaust(ResourceKind::Steps),
        Err(stopped),
        "the step budget is not at the stop boundary"
    );
    let result = encoder
        .solver
        .certificate
        .check_transient(crate::certify::TransientEvidence {
            site,
            clause,
            payload: crate::certify::TransientPayload::Theory(Some(payload)),
        });

    let cert = &encoder.solver.certificate;

    assert_eq!(
        cert.stopped,
        Some(stopped),
        "the stop is not recorded as today's reason"
    );
    assert!(
        cert.failed(),
        "a stopped submission does not fail the certificate"
    );
    assert_eq!(
        result,
        Err(crate::certify::TransientCertificateFailure::MISSING_PAYLOAD),
        "the stop did not return today's error: {result:?}"
    );
    let pending = cert.structural_capture.pending_links();

    assert!(pending.is_empty(), "pending survives the stop: {pending:?}");
}

#[test]
fn stop_clears_pending_on_plain_submission() {
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    {
        let cap = &mut encoder.solver.certificate.structural_capture;
        plant_pending(cap, vec![Var(0).pos()]);
        assert_eq!(cap.pending_links().len(), 1, "the seed did not land");
    }
    let stopped = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert_eq!(
        control.exhaust(ResourceKind::Steps),
        Err(stopped),
        "the step budget is not at the stop boundary"
    );
    let mut builder = CertificateBuilder::new(&snapshot).unwrap();
    let (_, mut step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(true),
        Box::new([]),
    );
    let result = encoder.solver.certificate.submit_ref(&mut step);

    assert_eq!(result, None, "the stopped submission was not refused");
    let cert = &encoder.solver.certificate;

    assert_eq!(
        cert.stopped,
        Some(stopped),
        "the stop is not recorded as today's reason"
    );
    assert!(
        cert.failed(),
        "a stopped submission does not fail the certificate"
    );
    let pending = cert.structural_capture.pending_links();

    assert!(pending.is_empty(), "pending survives the stop: {pending:?}");
}

#[test]
fn encoder_insertion_clears_pending() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(DISTINCT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert!(
        probe.pending.is_empty(),
        "direct call after a real check (the real path cannot interpose an encoder \
         insertion between a submission and a store: before_clause is encode-time \
         only, pending is search-time only): the check ends with pending"
    );

    {
        let cap = &mut encoder.solver.certificate.structural_capture;
        plant_pending(cap, vec![Var(0).pos()]);
        assert_eq!(cap.pending_links().len(), 1, "the seed did not land");
    }
    let accepted = encoder.solver.certificate.before_clause(
        &[Var(17).pos()],
        ClauseSource::OriginalAssertion,
        ArtifactId::LOCAL,
    );

    assert!(
        !accepted,
        "the insertion was accepted when the introduction queue is drained"
    );
    assert!(
        encoder
            .solver
            .certificate
            .structural_capture
            .pending_links()
            .is_empty(),
        "the encoder insertion did not clear pending: {:?}",
        encoder
            .solver
            .certificate
            .structural_capture
            .pending_links()
    );
    assert!(
        encoder.solver.certificate.failed(),
        "the drained-queue insertion does not fail the certificate"
    );
}

#[test]
fn check_end_clears_pending_after_the_unstored_final_submissions() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    assert_eq!(
        probe.result,
        SolveResult::Unsat,
        "the final submissions run on the real unsat path"
    );
    assert_eq!(
        probe
            .transient
            .iter()
            .filter(|(site, _)| {
                matches!(
                    site,
                    crate::certify::TransientSite::AssumptionAnalysis
                        | crate::certify::TransientSite::TerminalConflict
                )
            })
            .count(),
        2,
        "the final submissions differ from today's"
    );
    assert!(
        probe.pending.is_empty(),
        "pending survives the check end: {:?}",
        probe.pending
    );
}

#[test]
fn seal_clears_pending() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    {
        let cap = &mut encoder.solver.certificate.structural_capture;
        plant_pending(cap, vec![Var(0).pos()]);
        assert_eq!(
            cap.pending_links().len(),
            1,
            "direct seal (the real path seals only with an empty pending list: the \
             seal runs at check end, after solve has cleared pending): the seed did not land"
        );
    }

    let stamp = sat::retained::RetainedCheckId {
        owner: snapshot.owner(),
        incarnation: 1,
        ordinal: 0,
        capture: snapshot.capture_identity(),
    };
    let carrier = encoder
        .solver
        .certificate
        .seal_structural_capture(stamp)
        .expect("the capture seals");
    let sealed = carrier.graph();

    assert!(
        sealed.pending_links().is_empty(),
        "the seal did not clear pending: {:?}",
        sealed.pending_links()
    );
    assert_eq!(
        sealed.introductions().len(),
        probe.introductions,
        "the seal disturbed the capture graph"
    );
}

#[derive(Debug)]
struct RuptProbe {
    learned: u64,
    sat: bool,
    failed: bool,
    cap_failure: Option<ReplayIncompatibility>,
    links: usize,
    pending: usize,
}

fn run_rup_level<P: sat::certificate::ProofPolicy>(
    script: &str,
    level: UnsatEvidenceLevel,
) -> RuptProbe {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = CheckingCertificate::<P, RetainedTables>::with_level(&snapshot, level);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    let mut stats = EngineStats::default();
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut std::time::Instant::now(),
    );
    let cap = &certificate.structural_capture;
    RuptProbe {
        sat: matches!(answer, EngineAnswer::Sat(_)),
        failed: certificate.failed(),
        cap_failure: cap.failure(),
        links: cap.links().len(),
        pending: cap.pending_links().len(),
        learned: stats.sat.learned_clauses,
    }
}

#[test]
fn rup_policy_search_links_nothing_and_fails_nothing() {
    let script = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(assert (or a b))(assert (or (not a) c))(assert (or (not b) (not c)))(assert (or a c))(assert (or a b c))(check-sat)";
    let lemma = run_rup_level::<sat::certificate::NoLrat>(script, UnsatEvidenceLevel::Lemma);

    assert!(
        lemma.sat,
        "the lemma check is Sat, so the store runs: {lemma:?}"
    );
    assert!(!lemma.failed, "the lemma certificate failed: {lemma:?}");
    assert_eq!(
        lemma.cap_failure, None,
        "the lemma capture failed: {lemma:?}"
    );
    assert_eq!(
        lemma.links, 1,
        "the non-RUP search links the stored learned clause: {lemma:?}"
    );
    assert_eq!(
        lemma.pending, 0,
        "the non-RUP store cleared the pending list: {lemma:?}"
    );
    assert_eq!(
        lemma.learned, 1,
        "the lemma search stored one learned clause: {lemma:?}"
    );

    let full = run_rup_level::<sat::certificate::ProofIds>(script, UnsatEvidenceLevel::Full);

    assert!(full.sat, "the RUP check completes Sat: {full:?}");
    assert!(!full.failed, "the RUP certificate failed: {full:?}");
    assert_eq!(
        full.cap_failure, None,
        "the capture failed under RUP: {full:?}"
    );
    assert_eq!(full.links, 0, "the RUP search recorded links: {full:?}");
    assert_eq!(full.pending, 0, "pending survives under RUP: {full:?}");
    assert_eq!(
        full.learned, 1,
        "the search stored a learned clause for the gate to skip: {full:?}"
    );
}

#[test]
fn store_with_no_matching_pending_record_is_a_missing_recipe_rejection() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(DISTINCT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    let stored_artifact = probe.links[0].0;
    {
        let cap = &mut encoder.solver.certificate.structural_capture;
        plant_pending(cap, vec![Var(0).pos()]);
        assert_eq!(cap.pending_links().len(), 1, "the seed did not land");
    }
    let result = encoder
        .solver
        .with_artifacts_and_certificate(|registry, certificate| {
            ConsumptionSink::capture_transient_link(
                certificate,
                TransientStore::Clause(Box::from([Var(1).pos()])),
                stored_artifact,
                registry,
            )
        });

    assert_eq!(
        result,
        Err(ArtifactError::InvalidRetainedContext),
        "direct call (real path cannot reach: every store is preceded by its own \
         submission, so a matching pending record always exists): the no-match store \
         did not fail as today's"
    );
    assert_eq!(
        encoder.solver.certificate.structural_capture.failure(),
        Some(ReplayIncompatibility::MissingRecipe),
        "the capture rejection is not the typed MissingRecipe failure"
    );
    assert!(
        encoder.solver.certificate.failed(),
        "the certificate is not failed"
    );
    assert_eq!(
        encoder
            .solver
            .certificate
            .structural_capture
            .pending_links()
            .len(),
        1,
        "the no-match store is an error path: it does not consume the pending window: {:?}",
        encoder
            .solver
            .certificate
            .structural_capture
            .pending_links()
    );
}

#[test]
fn identical_artifact_body_links_are_legal() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(DISTINCT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    let probe = solve_and_read(&mut encoder, &snapshot, &control);

    // Two distinct submissions (distinct handles, distinct recipes) with the same body:
    // the store links both.
    let body: Vec<Lit> = vec![Var(0).pos(), Var(1).pos()];
    {
        let cap = &mut encoder.solver.certificate.structural_capture;
        let h1 = cap.step_of_record(0).expect("record 0 maps to a step");
        let h2 = cap.step_of_record(1).expect("record 1 maps to a step");
        let recipe1 = cap.introductions()[0].clone();
        let recipe2 = cap.introductions()[1].clone();
        cap.pending_links_mut_for_test().push(PendingTransient {
            handle: h1,
            recipe: recipe1,
            seq: u64::MAX,
            raw: Some(body.clone().into_boxed_slice()),
        });
        cap.pending_links_mut_for_test().push(PendingTransient {
            handle: h2,
            recipe: recipe2,
            seq: u64::MAX,
            raw: Some(body.clone().into_boxed_slice()),
        });
        assert_eq!(cap.pending_links().len(), 2, "the seeds did not land");
    }
    let stored_artifact = probe.links[0].0;
    let result = encoder
        .solver
        .with_artifacts_and_certificate(|registry, certificate| {
            certificate.structural_capture.store_transient_link(
                TransientStore::Clause(Box::from(body.clone())),
                stored_artifact,
                registry,
                &mut || Ok(()),
            )
        });
    assert!(
        matches!(result, Ok(())),
        "the identical-body store failed: {result:?}"
    );

    let cap = &encoder.solver.certificate.structural_capture;
    let matching = cap
        .links()
        .iter()
        .filter(|link| link.artifact == stored_artifact && same_set(link_body(link), &body))
        .count();

    assert_eq!(
        matching,
        2,
        "the identical (artifact, body) links are not recorded twice: {:?}",
        cap.links()
    );
    assert_eq!(
        cap.failure(),
        None,
        "the capture rejected the duplicate links: {:?}",
        cap.failure()
    );
    assert!(
        cap.pending_links().is_empty(),
        "the duplicate store did not consume pending: {:?}",
        cap.pending_links()
    );
    {
        // A reordered body (same set, different order) also links: the store matches by set.
        let cap = &mut encoder.solver.certificate.structural_capture;
        let h = cap.step_of_record(2).expect("record 2 maps to a step");
        let recipe = cap.introductions()[2].clone();
        cap.pending_links_mut_for_test().push(PendingTransient {
            handle: h,
            recipe,
            seq: u64::MAX,
            raw: Some(vec![Var(1).pos(), Var(0).pos()].into_boxed_slice()),
        });
        assert_eq!(
            cap.pending_links().len(),
            1,
            "the reordered seed did not land"
        );
    }
    let reordered_result =
        encoder
            .solver
            .with_artifacts_and_certificate(|registry, certificate| {
                certificate.structural_capture.store_transient_link(
                    TransientStore::Clause(Box::from(body.clone())),
                    stored_artifact,
                    registry,
                    &mut || Ok(()),
                )
            });
    assert!(
        matches!(reordered_result, Ok(())),
        "the reordered-body record (same set as the stored body, different order) did not link: \
         {reordered_result:?}"
    );
}

fn link_body(link: &super::super::structural_capture::CapturedTransientLink) -> &[Lit] {
    match &link.target {
        TransientLinkTarget::Clause(body) => body,
        TransientLinkTarget::RootUnit(unit) => std::slice::from_ref(unit),
    }
}

/// The epilogue runs once per solve and again before the Final record, and a later solve
/// re-collects the live stores: a survivor appends exactly once, so a repeated promotion
/// leaves the introductions untouched and every link names the single copy.
#[test]
fn repeated_promotion_appends_each_survivor_once() {
    let _recording = super::super::enable_history_recording();
    use crate::engine::sat::certificate::ProofPolicy;
    let (_session, snapshot, control) = prepared_script(TCONFLICT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = retained_producer(&snapshot, &control, &dag);
    encode_to_search(&mut encoder, &control);
    solve_and_read(&mut encoder, &snapshot, &control);
    {
        let cap = &encoder.solver.certificate.structural_capture;
        assert!(
            !cap.links().is_empty(),
            "no stored transient clause survived the search to re-promote"
        );
    }
    let before: Vec<_> = encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .to_vec();
    ProofPolicy::promote_transient(&mut encoder.solver.certificate);
    let cap = &encoder.solver.certificate.structural_capture;
    assert_eq!(
        before,
        cap.introductions().to_vec(),
        "a second epilogue re-appended the survivors"
    );
    for link in cap.links() {
        assert!(
            matches!(
                &cap.introductions()[link.record],
                IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
            ),
            "link record {} names a non-transient recipe",
            link.record
        );
    }
}
