//! Which owners defer artifact joins, and the fresh owner's antecedent-list ledger against pair composition over
//! whole scripts.

use super::*;
use crate::engine::artifact::{JoinShape, ShadowAudit};
use crate::session::AssertionId;

const TWO_ASSERTIONS: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)\
     (assert (or p q))(assert (or (not p) q))(check-sat)";

/// Decides every check of `script` with the fresh owner and validates each answer as the session does. Returns
/// how many checks were `sat` or `unsat`.
fn decide_script(script: &str) -> usize {
    let mut session = Session::new();
    let mut reader = SExprReader::new("deferred-joins.smt2");
    if reader.feed(script.as_bytes()).is_err() {
        return 0;
    }
    reader.finish();
    let mut decided = 0;
    while let Ok(ReadOutcome::Item(form)) = reader.next_form() {
        // A command that reads the result of a check fails here: no check is finalized.
        let Ok(outcome) = execute(&mut session, form, CheckLimits::default()) else {
            continue;
        };
        let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
            continue;
        };
        let Ok((snapshot, control)) = prepared.into_ready() else {
            continue;
        };
        match solve(&snapshot, &control, &mut EngineStats::default()) {
            EngineAnswer::Sat(mut candidate) => {
                candidate.reconstruct(&snapshot).unwrap();
                decided += 1;
            }
            EngineAnswer::Unsat(artifacts) => {
                artifacts.validate_for(&snapshot).unwrap();
                decided += 1;
            }
            _ => {}
        }
    }
    decided
}

fn scripts_below(directory: &std::path::Path, scripts: &mut Vec<std::path::PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            scripts_below(&path, scripts);
        } else if path
            .extension()
            .is_some_and(|extension| extension == "smt2")
        {
            scripts.push(path);
        }
    }
}

/// [`decide_script`] over `scripts`.
fn decide_scripts(scripts: &[std::path::PathBuf]) -> usize {
    scripts
        .iter()
        .map(|path| decide_script(&std::fs::read_to_string(path).unwrap()))
        .sum()
}

#[test]
fn fixture_scripts_agree_with_pair_composition_at_every_conclusion() {
    ShadowAudit::reset();
    let mut scripts = Vec::new();
    scripts_below(
        std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures")),
        &mut scripts,
    );
    assert!(scripts.len() > 100);
    let decided = decide_scripts(&scripts);
    let audit = ShadowAudit::totals();
    assert!(decided > 100, "{decided} checks decided");
    assert!(audit.comparisons >= decided, "{decided}: {audit:?}");
    assert_eq!(audit.rejections, 0, "{audit:?}");
    assert!(audit.joins > 0 && audit.materialized > 0, "{audit:?}");
}

/// The comparison over the scripts listed, one path per line, in the file `ENCODING_SAMPLE` names.
#[test]
#[ignore]
fn sample_scripts_agree_with_pair_composition_at_every_conclusion() {
    ShadowAudit::reset();
    let list = std::env::var("ENCODING_SAMPLE").unwrap();
    let scripts: Vec<_> = std::fs::read_to_string(list)
        .unwrap()
        .lines()
        .map(std::path::PathBuf::from)
        .collect();
    let decided = decide_scripts(&scripts);
    let audit = ShadowAudit::totals();
    eprintln!(
        "{} scripts, {decided} checks decided, {audit:?}",
        scripts.len()
    );
    assert!(audit.comparisons >= decided && audit.rejections == 0);
}

#[test]
fn a_root_conflict_found_while_encoding_passes_the_conclusion_check() {
    ShadowAudit::reset();
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert false)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = Encoder::new(&snapshot, &dag);
    encoder.encode(&control).unwrap();
    assert!(encoder.root_unsat);
    assert_eq!(ShadowAudit::totals().comparisons, 0);
    assert_eq!(
        answer_status(solve(&snapshot, &control, &mut EngineStats::default())),
        "unsat"
    );
    // The answer is published without a search; the ledger is concluded where it is exported.
    assert_eq!(ShadowAudit::totals().comparisons, 1);
}

#[test]
fn only_the_fresh_owner_with_the_disabled_sink_defers_joins() {
    const {
        assert!(<DeferredJoinSink as TransientCertificateSink>::DEFERS_ARTIFACT_JOINS);
        assert!(!<DisabledCertificateSink as TransientCertificateSink>::DEFERS_ARTIFACT_JOINS);
        assert!(!<BaseRecording as TransientCertificateSink>::DEFERS_ARTIFACT_JOINS);
        assert!(!<CheckingCertificate<'static> as TransientCertificateSink>::DEFERS_ARTIFACT_JOINS);
        assert!(
            !<CheckingCertificate<'static, sat::certificate::ProofIds> as TransientCertificateSink>::DEFERS_ARTIFACT_JOINS
        );
    }
    let (_session, snapshot, control) = prepared_script(TWO_ASSERTIONS);
    let dag = Dag::build(&snapshot, &control).unwrap();

    let mut fresh = Encoder::new(&snapshot, &dag);
    fresh.encode(&control).unwrap();
    assert_eq!(
        fresh.solver.artifact_join_shape(),
        JoinShape::AntecedentLists
    );

    let mut worker_base = Encoder::new_with_certificate(&snapshot, &dag, BaseRecording::default())
        .unwrap_or_else(|_| unreachable!());
    worker_base.encode(&control).unwrap();
    assert_eq!(worker_base.solver.artifact_join_shape(), JoinShape::Pairs);
    assert_eq!(fresh.submitted_clauses, worker_base.submitted_clauses);

    let mut checking =
        Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
            .ok()
            .unwrap();
    checking.encode(&control).unwrap();
    assert_eq!(checking.solver.artifact_join_shape(), JoinShape::Pairs);

    let mut retained = RetainedEngine::new(DisabledCertificateSink);
    assert_eq!(retained.solver.artifact_join_shape(), JoinShape::Pairs);
    project_retained(&snapshot, &control, &mut retained).unwrap();
    assert_eq!(retained.solver.artifact_join_shape(), JoinShape::Pairs);
}

#[test]
fn neither_disabled_sink_stores_proof_clauses() {
    fn no_lrat<C: sat::certificate::ProofPolicy<ProofClauses = sat::certificate::NoLrat>>(_: &C) {}
    no_lrat(&DisabledCertificateSink);
    no_lrat(&DeferredJoinSink);
    assert_eq!(
        std::mem::size_of::<<DeferredJoinSink as sat::certificate::ProofPolicy>::ProofClauses>(),
        0
    );
}

#[test]
fn a_sink_that_stores_proof_clauses_sees_one_leaf_per_assertion() {
    let (_session, snapshot, control) = prepared_script(TWO_ASSERTIONS);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .ok()
        .unwrap();
    encoder.encode(&control).unwrap();
    assert_eq!(encoder.solver.artifact_join_shape(), JoinShape::Pairs);
    let mut supports: Vec<(AssertionId, ArtifactId)> = Vec::new();
    for clause in &encoder.candidate.clauses {
        if !matches!(clause.source, ClauseSource::OriginalAssertion) {
            continue;
        }
        let metadata = encoder.candidate.metadata(&encoder.solver, clause).unwrap();
        let [source] = metadata.provenance().as_slice() else {
            panic!("an assertion leaf names one assertion: {metadata:?}")
        };
        if !supports.contains(&(*source, clause.artifact)) {
            supports.push((*source, clause.artifact));
        }
    }
    let [(first, first_leaf), (second, second_leaf)] = supports[..] else {
        panic!("two assertions, two leaves: {supports:?}")
    };
    assert_ne!(first, second);
    assert_ne!(first_leaf, second_leaf);
}
