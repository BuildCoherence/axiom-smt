#[test]
fn retained_assumption_gate_artifact_cause_is_preserved() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat-assuming (p))",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.compute_polarity();
    encoder.compute_assumption_dependencies();
    assert!(encoder.emit_certificate_inputs());
    encoder.encode_projection(&control).unwrap();
    let (term, _) = dag.assumption_terms[0];
    let metadata = dag.assumption_metadata(0);
    encoder.solver.corrupt_retained_binding_for_test(0);
    let before = encoder.solver.consumers_for_test();
    let artifact = encoder.assumption_artifact;
    let result = encoder.certified_root(term, InputOccurrence::Assumption(0), artifact, metadata);
    assert!(matches!(result, Err(EncodeAbort::Certificate)));
    assert_eq!(encoder.solver.consumers_for_test(), before);
    assert_eq!(
        encoder.solver.unknown_reason(),
        Some(SolveUnknown::Artifact(
            super::super::artifact::ArtifactError::InvalidRetainedContext
        ))
    );
    assert!(
        encoder.solver.certificate.raw_pending.is_some(),
        "failure preceded raw approval"
    );
    let (answer, certificate) = encoder.abort_answer(EngineAnswer::Incomplete, &control);
    let (answer, evidence) = certificate.finish_answer(answer);
    assert_eq!(evidence, None);
    assert!(
        matches!(
            answer,
            EngineAnswer::Rejected(super::super::artifact::ArtifactError::InvalidRetainedContext)
        ),
        "{}",
        answer_status(answer)
    );
}
