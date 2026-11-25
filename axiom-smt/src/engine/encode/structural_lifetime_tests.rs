use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::engine::artifact::{ArtifactMeta, PassDiscipline, ProvenanceSet, ValidityContext};
use crate::engine::encode::{CertificateEmission, CheckingCertificate, Dag, Encoder};
use crate::engine::retained::{RetainedEngine, RetainedTables};
use crate::engine::sat::{certificate::NoLrat, SolveResult};
use crate::engine::theory::{TheoryHub, UfOnly};

fn populations(capture: &StructuralCapture, registry: usize) -> [usize; 20] {
    [
        capture.pending.len(),
        capture.unpromoted.len(),
        capture.consumers.len(),
        capture.root_pins.len(),
        capture.closure_pins.len(),
        capture.links.len(),
        capture.link_slots.len(),
        capture.live_stores.len(),
        capture.introductions.len(),
        capture.fresh.len(),
        capture.scopes.len(),
        capture.steps.len(),
        capture.blocks.len(),
        capture.metadata.len(),
        capture.clauses.len(),
        capture.artifacts.len(),
        capture.artifact_indices.len(),
        capture.ancestry_store.node_count(),
        capture.normalizations.len(),
        registry,
    ]
}

fn physical_closure<
    T: crate::engine::theory::Theory,
    C: crate::engine::sat::certificate::ConsumptionSink,
>(
    solver: &crate::engine::sat::Solver<T, C>,
) -> Vec<(u32, Vec<u32>)> {
    let mut closure: Vec<_> = solver
        .consumers_for_test()
        .into_iter()
        .map(|consumer| {
            (consumer.artifact.raw(), {
                let mut literals: Vec<_> = consumer.lits.iter().map(|literal| literal.0).collect();
                literals.sort_unstable();
                literals
            })
        })
        .collect();
    closure.sort_unstable();
    closure
}

fn with_fixed_formula_history(inspect: impl FnOnce([usize; 20], &[[usize; 20]])) {
    let (_, snapshot, control) = crate::engine::encode::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate = CheckingCertificate::<NoLrat, RetainedTables>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(&control);
    let mut solver = crate::engine::sat::Solver::new_with_certificate(
        TheoryHub::<UfOnly>::new_uf_only(),
        certificate,
    );
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(&snapshot, &dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let body = encoder
        .solver
        .consumers_for_test()
        .into_iter()
        .find(|consumer| consumer.location.0 == "original" && consumer.lits.len() >= 3)
        .expect("encoded original has long native storage")
        .lits;
    let truth = encoder.true_lit;
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    encoder
        .solver
        .add_clause_with_artifact(&[truth], ArtifactId::LOCAL)
        .unwrap();
    let live = physical_closure(&encoder.solver);
    let baseline = populations(&encoder.solver.certificate.structural_capture, 0);
    let mut history = Vec::new();
    let mut deleted_producers = Vec::new();
    for _ in 0..8 {
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        let artifact = encoder
            .solver
            .admit_guarded_producer_artifact(&snapshot, metadata)
            .unwrap();
        encoder
            .solver
            .admit_redundant_with_artifact_for_test(&body, artifact)
            .unwrap();
        assert_eq!(
            encoder.solver.solve(&activation, &mut || false),
            SolveResult::Sat
        );
        encoder
            .solver
            .add_clause_with_artifact(&[truth], ArtifactId::LOCAL)
            .unwrap();
        assert!(encoder.solver.delete_one_matching_long_for_test(&body));
        encoder.solver.collect_garbage_for_test();
        assert_eq!(physical_closure(&encoder.solver), live);
        deleted_producers.push(artifact);
        history.push(populations(
            &encoder.solver.certificate.structural_capture,
            deleted_producers
                .iter()
                .filter(|&&id| encoder.solver.metadata_for_test(id).is_some())
                .count(),
        ));
    }
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    let mut sink = CheckingCertificate::<NoLrat, RetainedTables>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    sink.control = Some(&control);
    let retired = crate::engine::encode::retained_continuation::continue_checked(
        owner, sink, &snapshot, &control,
    )
    .unwrap_or_else(|_| panic!("unchanged live formula must replay"));
    let completed = crate::engine::encode::retained_continuation::complete_repeat(
        retired,
        &snapshot,
        &control,
        &mut crate::engine::encode::EngineStats::default(),
    )
    .unwrap();
    assert!(matches!(
        completed.answer,
        crate::engine::encode::EngineAnswer::Sat(_)
    ));
    inspect(baseline, &history);
}

fn table_returns_to_live_closure(index: usize) {
    with_fixed_formula_history(|baseline, history| {
        assert!(
            history
                .iter()
                .all(|entries| entries[index] <= baseline[index]),
            "table index {index}, live closure baseline {}, history {:?}",
            baseline[index],
            history
                .iter()
                .map(|entries| entries[index])
                .collect::<Vec<_>>()
        );
    });
}

#[test]
fn retained_lifetime_history_pending_returns_to_live_closure() {
    table_returns_to_live_closure(0);
}
#[test]
fn retained_lifetime_history_unpromoted_returns_to_live_closure() {
    table_returns_to_live_closure(1);
}
#[test]
fn retained_lifetime_history_consumers_returns_to_live_closure() {
    table_returns_to_live_closure(2);
}
#[test]
fn retained_lifetime_history_root_pins_returns_to_live_closure() {
    table_returns_to_live_closure(3);
}
#[test]
fn retained_lifetime_history_closure_pins_returns_to_live_closure() {
    table_returns_to_live_closure(4);
}
#[test]
fn retained_lifetime_history_links_returns_to_live_closure() {
    table_returns_to_live_closure(5);
}
#[test]
fn retained_lifetime_history_link_slots_returns_to_live_closure() {
    table_returns_to_live_closure(6);
}
#[test]
fn retained_lifetime_history_live_stores_returns_to_live_closure() {
    table_returns_to_live_closure(7);
}
#[test]
#[ignore = "Indexed recipe bodies survive after their last stored consumer is deleted"]
fn retained_lifetime_history_introductions_returns_to_live_closure() {
    table_returns_to_live_closure(8);
}
#[test]
fn retained_lifetime_history_fresh_returns_to_live_closure() {
    table_returns_to_live_closure(9);
}
#[test]
fn retained_lifetime_history_scopes_returns_to_live_closure() {
    table_returns_to_live_closure(10);
}
#[test]
#[ignore = "Consumed receipt lookup keys survive after their last stored consumer is deleted"]
fn retained_lifetime_history_steps_returns_to_live_closure() {
    table_returns_to_live_closure(11);
}
#[test]
fn retained_lifetime_history_blocks_returns_to_live_closure() {
    table_returns_to_live_closure(12);
}
#[test]
fn retained_lifetime_history_metadata_returns_to_live_closure() {
    table_returns_to_live_closure(13);
}
#[test]
fn retained_lifetime_history_clauses_returns_to_live_closure() {
    table_returns_to_live_closure(14);
}
#[test]
#[ignore = "Captured artifact metadata survives after its last stored consumer is deleted"]
fn retained_lifetime_history_artifacts_returns_to_live_closure() {
    table_returns_to_live_closure(15);
}
#[test]
#[ignore = "Captured artifact lookup keys survive after their last stored consumer is deleted"]
fn retained_lifetime_history_artifact_indices_returns_to_live_closure() {
    table_returns_to_live_closure(16);
}
#[test]
#[ignore = "Captured ancestry nodes survive after their last stored consumer is deleted"]
fn retained_lifetime_history_ancestry_returns_to_live_closure() {
    table_returns_to_live_closure(17);
}
#[test]
#[ignore = "Redundant root normalization records accumulate without live consumers"]
fn retained_lifetime_history_normalizations_returns_to_live_closure() {
    table_returns_to_live_closure(18);
}
#[test]
#[ignore = "Deleted producer metadata remains reachable in the artifact registry"]
fn retained_lifetime_history_registry_deleted_producers_release() {
    table_returns_to_live_closure(19);
}
