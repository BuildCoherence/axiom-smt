use super::*;
use crate::certify::qf_uf::{check_qf_uf, Certification};
use crate::certify::TheoryPayload;
use crate::command::{execute_node, CommandOutcomeKind, CommandRequest, SourceRecords};
use crate::engine::sat::observe::{Event, Observation};
use crate::model::complete_term_values;
use crate::query::{CheckLimits, ProofMode, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader, Syntax};
use crate::session::Session;
use std::mem::{size_of, size_of_val};

struct MemoryCounts {
    theory_payloads: usize,
    payload_bytes: usize,
    clause_bytes: usize,
    theory_log_bytes: usize,
    non_theory_submissions: usize,
    rup_hint_entries_upper_bound: usize,
    checker_peak_steps: usize,
    retained_lrat_literals: usize,
}

fn prepare_input(script: &str) -> (Session, QuerySnapshot, CheckControl) {
    let mut session = Session::new();
    let mut reader = SExprReader::new("provenance.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        let records = if session.config().proof_mode == ProofMode::Enabled {
            SourceRecords::Retained
        } else {
            SourceRecords::Omitted
        };
        let outcome = execute_node(
            &mut session,
            syntax.root(),
            CheckLimits::default(),
            SessionConfig::default(),
            records,
        )
        .unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome {
            let (snapshot, control) = prepared.into_ready().unwrap();
            return (session, snapshot, control);
        }
    }
    panic!("input has no check command");
}

fn verify_answer(
    answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    expected: &str,
) {
    match answer {
        EngineAnswer::Sat(mut candidate) => {
            assert_eq!(expected, "sat");
            candidate.reconstruct(snapshot).unwrap();
            let (values, _) = candidate.into_parts();
            let completed = complete_term_values(snapshot, &values, control).unwrap();
            assert!(matches!(
                check_qf_uf(snapshot, completed, control).unwrap(),
                Certification::Certified(_)
            ));
        }
        EngineAnswer::Unsat(artifacts) => {
            assert_eq!(expected, "unsat");
            artifacts.validate_for(snapshot).unwrap();
        }
        EngineAnswer::CertificateFailure(failure) => {
            panic!("certificate rejected: {failure:?}")
        }
        _ => panic!("probe did not produce the expected definitive answer"),
    }
}

#[inline(never)]
fn solve_cost(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    level: UnsatEvidenceLevel,
) -> EngineAnswer<crate::certify::TransientCertificateFailure> {
    solve_with_evidence(snapshot, control, stats, level).0
}

fn solve_memory<P: sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    stats: &mut EngineStats,
    level: UnsatEvidenceLevel,
) -> (
    EngineAnswer<crate::certify::TransientCertificateFailure>,
    MemoryCounts,
) {
    let _recording = enable_history_recording();
    let certificate = CheckingCertificate::<P>::with_level(snapshot, level);
    let (answer, certificate) = solve_with_certificate(snapshot, control, stats, certificate);
    let payloads = certificate.transient_theory_payloads();
    let payload_bytes: usize = payloads
        .iter()
        .map(|(_, payload)| {
            let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
            size_of::<TheoryPayload>()
                + size_of_val(literals.as_ref())
                + size_of_val(steps.as_ref())
        })
        .sum();
    let clause_bytes: usize = certificate
        .transient_raw()
        .iter()
        .filter(|(_, _, theory)| *theory)
        .map(|(_, clause, _)| size_of_val(clause.as_slice()))
        .sum();
    let non_theory_submissions = certificate
        .transient_raw()
        .iter()
        .filter(|(_, _, theory)| !*theory)
        .count();
    let variables = usize::try_from(stats.vars)
        .unwrap()
        .max(certificate.sat_terms.len());
    // A RUP schedule assigns each variable once before its final conflict hint.
    let rup_hint_entries_upper_bound = non_theory_submissions
        .checked_mul(variables.checked_add(1).unwrap())
        .unwrap();
    let counts = MemoryCounts {
        theory_payloads: payloads.len(),
        payload_bytes,
        clause_bytes,
        theory_log_bytes: payload_bytes
            + clause_bytes
            + payloads.len()
                * (size_of::<crate::certify::TransientEvidence>() - size_of::<TheoryPayload>()),
        non_theory_submissions,
        rup_hint_entries_upper_bound,
        checker_peak_steps: certificate.checker.peak_live_step_count(),
        retained_lrat_literals: if level == UnsatEvidenceLevel::Full {
            certificate.checker.retained_lrat_literals_for_test()
        } else {
            0
        },
    };
    (answer, counts)
}

#[test]
#[ignore = "supply AXIOM_PROVENANCE_INPUT, AXIOM_PROVENANCE_LEVEL and AXIOM_PROVENANCE_EXPECTED"]
#[allow(
    clippy::disallowed_methods,
    reason = "The ignored probe records elapsed wall time."
)]
fn provenance_cost_probe() {
    let path = std::env::var("AXIOM_PROVENANCE_INPUT").expect("input file is required");
    let level_name = std::env::var("AXIOM_PROVENANCE_LEVEL").expect("level is required");
    let level = match level_name.as_str() {
        "lemma" => UnsatEvidenceLevel::Lemma,
        "full" => UnsatEvidenceLevel::Full,
        _ => panic!("AXIOM_PROVENANCE_LEVEL must be lemma or full"),
    };
    let expected = std::env::var("AXIOM_PROVENANCE_EXPECTED").expect("expected answer is required");
    assert!(matches!(expected.as_str(), "sat" | "unsat"));
    let mode = std::env::var("AXIOM_PROVENANCE_MODE").unwrap_or_else(|_| "cost".into());
    assert!(matches!(mode.as_str(), "cost" | "memory"));
    let observe = match std::env::var("AXIOM_PROVENANCE_OBSERVE").as_deref() {
        Ok("1") => true,
        Err(std::env::VarError::NotPresent) | Ok("0") => false,
        _ => panic!("AXIOM_PROVENANCE_OBSERVE must be 0 or 1"),
    };
    assert!(
        !observe || mode == "memory",
        "observation changes timing cost"
    );
    let script = std::fs::read_to_string(path).unwrap();
    let (_session, snapshot, control) = prepare_input(&script);
    assert_eq!(snapshot.config().logic, crate::query::Logic::QfUf);
    let observation = observe.then(Observation::start);
    let mut stats = EngineStats::default();
    let started = Instant::now();
    let (answer, memory) = if mode == "cost" {
        (solve_cost(&snapshot, &control, &mut stats, level), None)
    } else {
        let (answer, counts) = match level {
            UnsatEvidenceLevel::Lemma => {
                solve_memory::<sat::certificate::NoLrat>(&snapshot, &control, &mut stats, level)
            }
            UnsatEvidenceLevel::Full => {
                solve_memory::<sat::certificate::ProofIds>(&snapshot, &control, &mut stats, level)
            }
            UnsatEvidenceLevel::Trusted => unreachable!(),
        };
        (answer, Some(counts))
    };
    let elapsed = started.elapsed();
    verify_answer(answer, &snapshot, &control, &expected);
    let mut assigned = 0usize;
    let mut artifact_reads = 0usize;
    let mut analyses = 0usize;
    let mut reason_reads = 0usize;
    if let Some(observation) = &observation {
        for event in observation.take() {
            match event {
                Event::Assigned(..) => assigned += 1,
                Event::Consumed(..) => artifact_reads += 1,
                Event::AnalysisStarted(..) => analyses += 1,
                Event::ReasonConsumed(..) => reason_reads += 1,
                _ => {}
            }
        }
    }
    println!(
        "PROVENANCE {{\"level\":\"{level_name}\",\"mode\":\"{mode}\",\"answer\":\"{expected}\",\"skip_test_recomputes_env\":{},\"elapsed_ns\":{},\"dag_ns\":{},\"encode_ns\":{},\"symmetry_ns\":{},\"eq_learn_ns\":{},\"search_ns\":{},\"model_ns\":{},\"variables\":{},\"clauses\":{},\"conflicts\":{},\"learned_clauses\":{},\"theory_conflicts\":{},\"explanations\":{}}}",
        std::env::var_os("AXIOM_SMT_SKIP_TEST_RECOMPUTES").is_some(),
        elapsed.as_nanos(),
        stats.dag_time.as_nanos(),
        stats.encode_time.as_nanos(),
        stats.symmetry_time.as_nanos(),
        stats.eq_learn_time.as_nanos(),
        stats.search_time.as_nanos(),
        stats.model_time.as_nanos(),
        stats.vars,
        stats.clauses,
        stats.sat.conflicts,
        stats.sat.learned_clauses,
        stats.sat.theory_conflicts,
        stats.sat.explanations,
    );
    if let Some(memory) = memory {
        let estimate = if observe {
            (assigned + artifact_reads + analyses).to_string()
        } else {
            "null".into()
        };
        println!(
            "PROVENANCE_MEMORY {{\"level\":\"{level_name}\",\"theory_payloads\":{},\"theory_payload_bytes\":{},\"theory_clause_literal_bytes\":{},\"theory_log_bytes\":{},\"non_theory_submissions\":{},\"rup_hint_entries_upper_bound\":{},\"checker_peak_steps\":{},\"retained_lrat_literals\":{},\"observation_enabled\":{observe},\"assigned_events\":{assigned},\"artifact_reads\":{artifact_reads},\"analysis_events\":{analyses},\"reason_reads\":{reason_reads},\"antecedent_reference_estimate\":{estimate}}}",
            memory.theory_payloads,
            memory.payload_bytes,
            memory.clause_bytes,
            memory.theory_log_bytes,
            memory.non_theory_submissions,
            memory.rup_hint_entries_upper_bound,
            memory.checker_peak_steps,
            memory.retained_lrat_literals,
        );
    }
}
