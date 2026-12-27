use super::*;
use crate::engine::hash::FxHashSet;
use crate::session::AssertionId;

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum CoreAnswer {
    Unsat(Vec<AssertionId>),
    Sat,
    Unknown,
    Stopped(StopReason),
}

#[derive(Default)]
pub(crate) struct SelectorSink {
    selectors: FxHashMap<AssertionId, Lit>,
    ordered: Vec<(AssertionId, Lit)>,
    clause: Vec<Lit>,
    /// While true, each guarded clause is recorded in `guarded`.
    recording: bool,
    /// Per name: the literals of the one clause guarded by its selector alone, or `None` once the
    /// name has a second guarded clause or shares one with another name.
    guarded: FxHashMap<AssertionId, Option<Vec<Lit>>>,
}

impl TransientCertificateSink for SelectorSink {
    type Failure = std::convert::Infallible;
    const CHECK_TRANSIENT: bool = false;
    const DEFERS_ARTIFACT_JOINS: bool = true;
    const PLACED_PROPAGATION: bool = false;
    const ACTIVATION_ASSUMPTIONS: bool = true;
    fn check_transient(
        &mut self,
        _evidence: crate::certify::TransientEvidence,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl super::super::sat::certificate::ProofPolicy for SelectorSink {
    type ProofClauses = super::super::sat::certificate::NoLrat;
}

impl CertificateEmission for SelectorSink {
    const ENABLED: bool = false;
    const GUARDS: bool = true;

    fn insert_emission<T: super::super::theory::Theory>(
        solver: &mut Solver<T, Self>,
        _snapshot: &QuerySnapshot,
        literals: &[Lit],
        artifact: ArtifactId,
    ) -> Result<bool, Self::Error> {
        let metadata = solver.artifact_metadata(artifact)?;
        let mut clause = std::mem::take(&mut solver.certificate.clause);
        clause.clear();
        for id in metadata.provenance().as_slice() {
            if let Some(&selector) = solver.certificate.selectors.get(id) {
                clause.push(!selector);
            }
        }
        if solver.certificate.recording {
            let sink = &mut solver.certificate;
            let sole = clause.len() == 1;
            for id in metadata.provenance().as_slice() {
                if sink.selectors.contains_key(id) {
                    sink.guarded
                        .entry(*id)
                        .and_modify(|entry| *entry = None)
                        .or_insert_with(|| sole.then(|| literals.to_vec()));
                }
            }
        }
        clause.extend_from_slice(literals);
        let result = solver.add_clause_with_artifact(&clause, artifact);
        solver.certificate.clause = clause;
        result
    }
}

fn prepare<'d>(
    snapshot: &'d QuerySnapshot,
    dag: &'d Dag,
    named: &[AssertionId],
    control: &CheckControl,
) -> Result<Encoder<'d, SelectorSink>, CoreAnswer> {
    prepare_recording(snapshot, dag, named, control, false)
}

/// [`prepare`], recording each name's guarded clauses during the encode when `record` is set
/// (read back by [`negations`]).
fn prepare_recording<'d>(
    snapshot: &'d QuerySnapshot,
    dag: &'d Dag,
    named: &[AssertionId],
    control: &CheckControl,
    record: bool,
) -> Result<Encoder<'d, SelectorSink>, CoreAnswer> {
    control.poll().map_err(CoreAnswer::Stopped)?;
    let requested: FxHashSet<_> = named.iter().copied().collect();
    if !snapshot.assumptions().is_empty()
        || requested.len() != named.len()
        || requested.iter().any(|&id| !snapshot.contains_assertion(id))
        || snapshot
            .assertions()
            .iter()
            .any(|assertion| requested.contains(&assertion.id) != assertion.original_name.is_some())
    {
        return Err(CoreAnswer::Unknown);
    }
    let mut encoder = Encoder::new_with_certificate(snapshot, dag, SelectorSink::default())
        .unwrap_or_else(|_| unreachable!("selector initialization cannot reject"));
    for assertion in snapshot.assertions() {
        if requested.contains(&assertion.id) {
            let selector = encoder.new_var().pos();
            encoder.solver.freeze_var(selector.var());
            encoder
                .solver
                .certificate
                .selectors
                .insert(assertion.id, selector);
            encoder
                .solver
                .certificate
                .ordered
                .push((assertion.id, selector));
        }
    }
    encoder.solver.certificate.recording = record;
    let encoded = encoder.encode(control);
    encoder.solver.certificate.recording = false;
    encoded.map_err(encode_failure)?;
    Ok(encoder)
}

/// The negation of each name whose assertion was encoded as one guarded clause, as the cube of
/// that clause's opposite literals; the recorded clauses are released. Each literal of the clause
/// implies its disjunct of the assertion (a Tseitin literal through its unguarded definition), so
/// the negated assertion implies the cube: a refutation of the other names with the cube assumed
/// shows they imply the name. A name encoded as several clauses, or sharing a guarded clause with
/// another name, has no entry.
fn negations(encoder: &mut Encoder<'_, SelectorSink>) -> FxHashMap<AssertionId, Vec<Lit>> {
    std::mem::take(&mut encoder.solver.certificate.guarded)
        .into_iter()
        .filter_map(|(id, clause)| Some((id, clause?.iter().map(|&lit| !lit).collect())))
        .collect()
}

fn encode_failure(reason: EncodeAbort) -> CoreAnswer {
    match reason {
        EncodeAbort::Stopped(reason) => CoreAnswer::Stopped(reason),
        EncodeAbort::Certificate | EncodeAbort::Projection => CoreAnswer::Unknown,
    }
}

fn ready(snapshot: &QuerySnapshot, encoder: &mut Encoder<'_, SelectorSink>) -> bool {
    encoder.solver.validate_artifact_admission(snapshot).is_ok()
        && encoder.candidate.validate_for(&encoder.solver).is_ok()
}

fn search(
    snapshot: &QuerySnapshot,
    encoder: &mut Encoder<'_, SelectorSink>,
    control: &CheckControl,
    assumptions: &[Lit],
) -> CoreAnswer {
    if let Err(reason) = control.poll() {
        return CoreAnswer::Stopped(reason);
    }
    if !ready(snapshot, encoder) {
        return CoreAnswer::Unknown;
    }
    let result = encoder
        .solver
        .solve(assumptions, &mut || control.poll().is_err());
    finish_search(snapshot, encoder, control, assumptions, result)
}

fn finish_search(
    snapshot: &QuerySnapshot,
    encoder: &mut Encoder<'_, SelectorSink>,
    control: &CheckControl,
    assumptions: &[Lit],
    result: SolveResult,
) -> CoreAnswer {
    if let Err(reason) = control.poll() {
        return CoreAnswer::Stopped(reason);
    }
    if !ready(snapshot, encoder) {
        return CoreAnswer::Unknown;
    }
    match result {
        SolveResult::Sat => CoreAnswer::Sat,
        SolveResult::Unsat => {
            let failed: FxHashSet<_> = encoder
                .solver
                .failed_assumptions()
                .iter()
                .copied()
                .collect();
            let assumed: FxHashSet<_> = assumptions.iter().copied().collect();
            if !failed.is_subset(&assumed) {
                return CoreAnswer::Unknown;
            }
            CoreAnswer::Unsat(
                encoder
                    .solver
                    .certificate
                    .ordered
                    .iter()
                    .filter_map(|&(id, selector)| failed.contains(&selector).then_some(id))
                    .collect(),
            )
        }
        SolveResult::Unknown => CoreAnswer::Unknown,
    }
}

/// Search hint only. Remove disjoint conflicts on one encoding, then
/// restore bounds greedily. The result is a set of *relaxed* names, never
/// a refutation or a core of the source query.
#[cfg(any(test, feature = "certify"))]
pub(crate) fn relax_ranges(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
) -> Result<Option<Vec<AssertionId>>, StopReason> {
    let dag = Dag::build(snapshot, control)?;
    let mut encoder = match prepare(snapshot, &dag, named, control) {
        Ok(encoder) => encoder,
        Err(CoreAnswer::Stopped(reason)) => return Err(reason),
        Err(_) => return Ok(None),
    };
    let mut assumptions: Vec<_> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, lit)| lit)
        .collect();
    let mut removed = Vec::new();
    loop {
        match search(snapshot, &mut encoder, control, &assumptions) {
            CoreAnswer::Sat => break,
            CoreAnswer::Stopped(reason) => return Err(reason),
            CoreAnswer::Unsat(core) if !core.is_empty() && removed.len() + core.len() <= 64 => {
                let failed = encoder.solver.failed_assumptions();
                assumptions.retain(|lit| !failed.contains(lit));
                removed.extend(core);
            }
            _ => return Ok(None),
        }
    }
    let mut relaxed = Vec::new();
    for id in removed {
        assumptions.push(encoder.solver.certificate.selectors[&id]);
        match search(snapshot, &mut encoder, control, &assumptions) {
            CoreAnswer::Sat => {}
            CoreAnswer::Unsat(_) => {
                assumptions.pop();
                relaxed.push(id);
            }
            CoreAnswer::Stopped(reason) => return Err(reason),
            CoreAnswer::Unknown => return Ok(None),
        }
    }
    Ok(Some(relaxed))
}

pub(crate) fn extract(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    control: &CheckControl,
    stats: &mut EngineStats,
) -> CoreAnswer {
    #[allow(clippy::disallowed_methods, reason = "R B263")]
    let mut mark = Instant::now();
    let dag = match Dag::build(snapshot, control) {
        Ok(dag) => dag,
        Err(reason) => return CoreAnswer::Stopped(reason),
    };
    stats.dag_time = lap(&mut mark);
    stats.dag_nodes = dag.len() as u64;
    let mut encoder = match prepare(snapshot, &dag, named, control) {
        Ok(encoder) => encoder,
        Err(answer) => return answer,
    };
    stats.encode_time = lap(&mut mark);
    stats.learned_equalities = match encoder.assert_implied_equalities() {
        Ok(count) => count as u64,
        Err(reason) => return encode_failure(reason),
    };
    stats.eq_learn_time = lap(&mut mark);
    let assumptions: Vec<_> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, selector)| selector)
        .collect();
    let answer = search(snapshot, &mut encoder, control, &assumptions);
    stats.search_time = lap(&mut mark);
    encoder.record_sizes(stats);
    answer
}

#[cfg(any(test, feature = "certify"))]
#[path = "unsat_core_selfcheck.rs"]
pub(crate) mod selfcheck;
#[path = "unsat_core_shrink.rs"]
pub(crate) mod shrink;

#[cfg(test)]
#[path = "unsat_core_tests.rs"]
mod tests;
