use super::super::structural_capture::*;
use super::*;

fn complete_capture_count(sink: &RetainedCheckingCertificate<'_>) {
    assert_eq!(
        (sink.structural_capture.introductions().len()
            + sink.structural_capture.dead_records()
            + sink.structural_capture.never_stored_submissions()) as u32,
        sink.checker.emitted_step_count(),
        "every accepted producer is retained, released, or never stored"
    );
    let capture = &sink.structural_capture;
    assert_eq!(
        capture.observed_records().len() as u32,
        sink.checker.emitted_step_count()
    );
    for (handle, observed) in capture.observed_records() {
        if let Some(index) = capture.record_of_step(*handle) {
            assert_eq!(
                &capture.introductions()[index],
                observed,
                "the retained producer preserves its accepted recipe"
            );
        }
    }
}

fn assert_owned_metadata(
    sink: &RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
    dag: &Dag,
) {
    let capture = &sink.structural_capture;
    assert!(capture.binding().matches_snapshot(snapshot));
    for (index, record) in capture.introductions().iter().enumerate() {
        if let IntroductionRecipe::Scope { support, .. } = record {
            assert_eq!(
                &**support,
                capture.metadata()[&index].provenance().as_slice()
            );
        }
        if let IntroductionRecipe::Root { occurrence, .. } = record {
            let expected = match *occurrence {
                InputOccurrence::Assertion(id) => {
                    let i = snapshot
                        .assertions()
                        .iter()
                        .position(|a| a.id == id)
                        .unwrap();
                    let meta = &capture.metadata()[&index];
                    assert_eq!(meta.provenance(), dag.assertion_provenance(i));
                    assert!(meta.validate_for(snapshot).is_ok());
                    continue;
                }
                InputOccurrence::Assumption(i) => dag.assumption_metadata(i as usize),
            };
            assert_eq!(&capture.metadata()[&index], expected);
        }
    }
    for artifact in capture.artifacts() {
        assert!(artifact.metadata.validate_for(snapshot).is_ok());
    }
    assert_eq!(capture.clauses().len(), sink.consumed().len());
    for (i, (owned, (accepted, body))) in capture.clauses().iter().zip(sink.consumed()).enumerate()
    {
        assert!(
            capture.artifacts().iter().any(|a| a.id == owned.artifact),
            "accepted source artifact owned even without insertion"
        );
        assert_eq!(owned.ordinal, accepted.index);
        assert_eq!(owned.source, sink.sources()[i]);
        let clauses = match &capture.introductions()[owned.record] {
            IntroductionRecipe::Root { clauses, .. }
            | IntroductionRecipe::Definition { clauses, .. }
            | IntroductionRecipe::DefaultEncoding { clauses, .. }
            | IntroductionRecipe::TermIte { clauses, .. }
            | IntroductionRecipe::Proxy { clauses, .. } => &clauses[owned.ordinal as usize],
            IntroductionRecipe::ImpliedEquality { clause, .. } => clause,
            IntroductionRecipe::Orbit(_) => continue,
            _ => panic!("captured checked clause producer"),
        };
        assert_eq!(&**clauses, body);
    }
}

#[test]
fn retained_capture_real_roots_include_empty_lowering_and_rewrites() {
    let _recording = super::super::enable_history_recording();
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert true)(assert (and p (or p q)))(assert p)(assert p)(check-sat-assuming (q))",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)",
    ] {
        let (_session,snapshot,control)=prepared_script(script);
        let dag=Dag::build(&snapshot,&control).unwrap();
        let mut encoder=checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot,&control,&dag);
        encoder.encode(&control).unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        complete_capture_count(&encoder.solver.certificate);
        let sink=&encoder.solver.certificate;
        assert_eq!(sink.structural_capture.introductions().iter().filter(|r|matches!(r,IntroductionRecipe::Root {lowered:true,..})).count(),sink.counts.lowered_roots);
        assert_eq!(sink.structural_capture.introductions().iter().filter(|r|matches!(r,IntroductionRecipe::Root {lowered:false,..})).count(),sink.counts.roots - sink.counts.lowered_roots);

        assert_owned_metadata(&encoder.solver.certificate,&snapshot,&dag);
    }
}

#[test]
fn retained_capture_real_ite_proxy_and_scoped_implied_equality() {
    let _recording = super::super::enable_history_recording();
    for script in [
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
    ] {
        let (_session,snapshot,control)=prepared_script(script);
        let dag=Dag::build(&snapshot,&control).unwrap();
        let mut encoder=checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot,&control,&dag);
        encoder.encode(&control).unwrap();
        encoder.assert_implied_equalities().unwrap();
        assert!(encoder.solver.certificate.ready_for_search(), "{:?}",encoder.solver.certificate.failure);
        complete_capture_count(&encoder.solver.certificate);
        assert_owned_metadata(&encoder.solver.certificate,&snapshot,&dag);
        if !snapshot.assumptions().is_empty() {
            assert_source_scoped_implied_equalities(&encoder.solver.certificate, &snapshot);
        }
    }
}

fn assert_source_scoped_implied_equalities(
    sink: &RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
) {
    let capture = &sink.structural_capture;
    let mut count = 0;
    for (record, recipe) in capture.introductions().iter().enumerate() {
        let IntroductionRecipe::ImpliedEquality { source, scope, .. } = recipe else {
            continue;
        };
        let InputOccurrence::Assertion(source) = *source else {
            panic!("assertion-owned implied equality");
        };
        let IntroductionRecipe::Scope {
            support,
            assumptions,
        } = &capture.introductions()[*scope]
        else {
            panic!("owned equality support scope");
        };
        assert_eq!(&**support, &[source]);
        assert!(assumptions.is_empty());
        let metadata = &capture.metadata()[&record];
        assert_eq!(metadata.provenance().as_slice(), &[source]);
        assert_eq!(
            metadata.validity(),
            &ValidityContext::Scoped(ScopeToken::for_assertion(snapshot, source).unwrap())
        );
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        count += 1;
    }
    assert!(count > 0, "captured source-scoped equality");
    assert_eq!(count, sink.counts.implied_equalities);
}

#[test]
fn retained_capture_real_ordered_symmetry_premises() {
    let _recording = super::super::enable_history_recording();
    for &(_, body, _) in cases::SYMMETRY_CASES {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        encoder.encode(&control).unwrap();
        assert!(encoder.assert_symmetry_breaking() > 0);
        assert!(
            encoder.solver.certificate.ready_for_search(),
            "{:?}",
            encoder.solver.certificate.failure
        );
        complete_capture_count(&encoder.solver.certificate);
        assert_ordered_orbit(&encoder.solver.certificate, &snapshot, &dag);
    }
}

#[test]
fn retained_capture_real_ordered_euf_before_consumed_disposal() {
    let _recording = super::super::enable_history_recording();
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const r Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))",
        "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (Bool) U)(assert (= a b))(assert (distinct (f (= a c)) (f (= b c))))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (Bool) U)(assert (distinct (f (= a b)) (f (= b a))))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun gab () Bool (= (g (f a)) (g (f b))))(check-sat-assuming (ab (not gab)))",
    ] {
        let (_session,snapshot,control)=prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag=Dag::build(&snapshot,&control).unwrap();
        let encoder=checked_producer_with_retention::<crate::engine::retained::RetainedTables>(&snapshot,&control,&dag);
        let (answer,sink)=solve_with_encoder(&snapshot,&control,&mut EngineStats::default(),encoder,&mut Instant::now());
        assert!(matches!(answer,EngineAnswer::Unsat(_)), "{:?}",sink.failure);
        assert!(!sink.transient_theory_payloads().is_empty());
        complete_capture_count(&sink);
        assert_ordered_theory(&sink,&snapshot);
    }
}

#[test]
fn retained_capture_normalization_owns_actual_source_parents_and_result() {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    use crate::engine::sat::observe::{Event, Observation};
    let (_session,snapshot,control)=prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert (or (not p) q))(assert (or (not q) r))(assert r)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let observer = Observation::start();
    let mut certificate =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .ok()
        .unwrap();
    let result = encoder.encode(&control);
    assert!(
        result.is_ok(),
        "{result:?}, {:?}, {:?}, {:?}",
        encoder.solver.certificate.failure,
        encoder.solver.certificate.structural_capture.failure(),
        encoder
            .solver
            .certificate
            .structural_capture
            .normalizations()
    );
    assert!(encoder.solver.certificate.ready_for_search());
    let captured = &encoder.solver.certificate.structural_capture;
    let normalized: Vec<_> = captured
        .normalizations()
        .iter()
        .filter_map(|r| match r.outcome {
            RootNormalizationOutcome::Simplified(id) => {
                Some((r.source_artifact, id, r.source.to_vec(), r.output.to_vec()))
            }
            _ => None,
        })
        .collect();
    let actual: Vec<_> = observer
        .take()
        .into_iter()
        .filter_map(|e| match e {
            Event::Normalized(a, b, c, d) => Some((a, b, c, d)),
            _ => None,
        })
        .collect();
    assert_eq!(normalized, actual);
    assert!(captured
        .normalizations()
        .iter()
        .any(|r| !r.reasons.is_empty()
            && matches!(r.outcome, RootNormalizationOutcome::Simplified(_))));
    assert!(captured
        .normalizations()
        .iter()
        .any(|r| matches!(r.outcome, RootNormalizationOutcome::Satisfied(_))));
    for event in captured.normalizations() {
        let mut parents = vec![event.source_artifact];
        parents.extend(event.reasons.iter().map(|(_, a)| *a));
        if let RootNormalizationOutcome::Simplified(id) = event.outcome {
            parents.push(id);
        }
        for id in parents {
            let owned = captured
                .artifacts()
                .iter()
                .find(|a| a.id == id)
                .expect("every normalization parent owned");
            assert!(owned.ancestry == encoder.solver.captured_ancestry_for_test(id));
            assert_eq!(
                owned.metadata,
                encoder.solver.artifact_metadata(id).unwrap()
            );
        }
    }
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    drop(encoder);
    assert_eq!(
        capture
            .normalizations()
            .iter()
            .filter(|r| matches!(r.outcome, RootNormalizationOutcome::Simplified(_)))
            .count(),
        actual.len()
    );
    assert!(!capture.artifacts().is_empty());
}

#[test]
fn retained_capture_normalization_first_seen_parents_need_the_reason_capture() {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (or (not p) q))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|c| panic!("first-check certificate: {:?}", c.failure));
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let first = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    let true_var = encoder.true_lit.var();
    let roots: Vec<_> = first
        .normalizations()
        .iter()
        .filter(|e| e.source.iter().all(|lit| lit.var() != true_var))
        .collect();
    assert_eq!(roots.len(), 2, "each root normalizes against level-0 state");
    let p_event = roots
        .iter()
        .find(|e| e.reasons.is_empty())
        .expect("the unit root normalizes with no reasons");
    let nq_event = roots
        .iter()
        .find(|e| !e.reasons.is_empty())
        .expect("the binary root normalizes against the unit");
    let p_root = p_event.source_artifact;
    let p_lit = p_event.source[0];
    assert_eq!(nq_event.reasons.as_ref(), [(!p_lit, p_root)]);
    let RootNormalizationOutcome::Simplified(q_unit) = nq_event.outcome else {
        panic!("check-1 (not p | q) simplifies to the level-0 unit");
    };
    assert_ne!(q_unit, p_root);
    // Re-adding the unit root under a fresh artifact finds p already true
    // at level 0, so the only recorded justification is the pass-1 unit
    // clause: p_root enters this capture solely as a normalization reason.
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .expect("local scaffolding metadata");
    let new_root = encoder
        .solver
        .admit_artifact(&snapshot, metadata)
        .expect("root artifact admitted");
    assert!(encoder
        .solver
        .add_clause_with_artifact(std::slice::from_ref(&p_lit), new_root)
        .expect("already-true root re-admitted"));
    let capture = &encoder.solver.certificate.structural_capture;
    let [ev] = capture.normalizations() else {
        panic!("re-added root records exactly one normalization");
    };
    assert_eq!(ev.source_artifact, new_root);
    assert!(matches!(
        ev.outcome,
        RootNormalizationOutcome::Satisfied(lit) if lit == p_lit
    ));
    assert_eq!(ev.reasons.as_ref(), [(!p_lit, p_root)]);
    assert!(
        !capture.normalizations().iter().any(|e| {
            e.source_artifact == p_root
                || matches!(
                    e.outcome,
                    RootNormalizationOutcome::Simplified(x) if x == p_root
                )
        }),
        "p_root is not a source or output of any captured event"
    );
    let owned = capture
        .artifacts()
        .iter()
        .find(|a| a.id == p_root)
        .unwrap_or_else(|| panic!("normalization parent not owned"));
    assert!(
        owned.ancestry == encoder.solver.captured_ancestry_for_test(p_root),
        "parent ancestry matches the live registry"
    );
    assert_eq!(
        owned.metadata,
        encoder.solver.artifact_metadata(p_root).unwrap()
    );
}

#[test]
fn retained_capture_normalization_parent_reached_twice_is_owned_once() {
    use crate::engine::sat::certificate::RootNormalizationOutcome;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (or (not p) q))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate =
        RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|c| panic!("first-check certificate: {:?}", c.failure));
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    let capture = &encoder.solver.certificate.structural_capture;
    let true_var = encoder.true_lit.var();
    let roots: Vec<_> = capture
        .normalizations()
        .iter()
        .filter(|e| e.source.iter().all(|lit| lit.var() != true_var))
        .collect();
    let unit = roots
        .iter()
        .find(|e| e.reasons.is_empty())
        .expect("the unit root normalizes with no reasons");
    let shared = unit.source_artifact;
    assert!(matches!(
        unit.outcome,
        RootNormalizationOutcome::Simplified(result) if result == shared
    ));
    let users = capture
        .normalizations()
        .iter()
        .filter(|e| e.source_artifact == shared || e.reasons.iter().any(|&(_, id)| id == shared))
        .count();
    assert_eq!(
        users, 2,
        "the unit root is a source and a justification parent"
    );
    let owned: Vec<_> = capture
        .artifacts()
        .iter()
        .filter(|a| a.id == shared)
        .collect();
    assert_eq!(owned.len(), 1, "parent reached twice is owned once");
    assert!(
        owned[0].ancestry == encoder.solver.captured_ancestry_for_test(shared),
        "parent ancestry matches the live registry"
    );
    assert_eq!(
        owned[0].metadata,
        encoder.solver.artifact_metadata(shared).unwrap()
    );
}

fn golden_node(
    capture: &StructuralCapture,
    snapshot: &QuerySnapshot,
    node: crate::certify::QfUfNode,
) -> CapturedUfNode {
    use crate::certify::{QfUfNode, QfUfTerm};
    let term = |t| match t {
        QfUfTerm::Term(t) => CapturedUfTerm::Term(capture.original_term(snapshot, t)),
        QfUfTerm::Bool(b) => CapturedUfTerm::Bool(b),
    };
    match node {
        QfUfNode::Term(t) => CapturedUfNode::Term(capture.original_term(snapshot, t)),
        QfUfNode::Bool(b) => CapturedUfNode::Bool(b),
        QfUfNode::Equality([a, b]) => CapturedUfNode::Equality([term(a), term(b)]),
    }
}

fn assert_ordered_theory(sink: &RetainedCheckingCertificate<'_>, snapshot: &QuerySnapshot) {
    use crate::certify::{QfUfOrderedStep as S, TheoryPayload};
    let capture = &sink.structural_capture;
    let owned: Vec<_> = capture
        .observed_introductions()
        .filter_map(|r| match r {
            IntroductionRecipe::Theory(t) => Some(t),
            _ => None,
        })
        .collect();
    assert_eq!(owned.len(), sink.transient_theory_payloads().len());
    for (record, (_, payload)) in owned.iter().zip(sink.transient_theory_payloads()) {
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        assert_eq!(
            record.literals.to_vec(),
            literals
                .iter()
                .map(|&n| golden_node(capture, snapshot, n))
                .collect::<Vec<_>>()
        );
        let expected: Vec<_> = steps
            .iter()
            .map(|s| match *s {
                S::Congruence {
                    left,
                    right,
                    swapped,
                } => CapturedUfStep::Congruence {
                    left: golden_node(capture, snapshot, left),
                    right: golden_node(capture, snapshot, right),
                    swapped,
                },
                S::EqualityTrue { node } => CapturedUfStep::EqualityTrue {
                    node: golden_node(capture, snapshot, node),
                },
                S::EqualityFalse { node } => CapturedUfStep::EqualityFalse {
                    node: golden_node(capture, snapshot, node),
                },
                S::EqualityArguments { node } => CapturedUfStep::EqualityArguments {
                    node: golden_node(capture, snapshot, node),
                },
            })
            .collect();
        assert_eq!(&*record.steps, expected);
    }
    let raw: Vec<_> = sink
        .transient_raw()
        .iter()
        .filter(|(_, _, theory)| *theory)
        .collect();
    assert_eq!(owned.len(), raw.len());
    for (record, (_, body, _)) in owned.iter().zip(raw) {
        let expected: Vec<_> = body
            .iter()
            .filter_map(|lit| {
                let physical = Var(lit.variable).lit(!lit.positive);
                let projected = sink.project_literal(*lit).unwrap()?;
                let (term, polarity) = sink.sat_terms[lit.variable as usize].unwrap();
                assert_eq!(physical.is_negated(), !projected.positive);
                Some(CapturedLiteral {
                    atom: CapturedAtom::Term(capture.original_term(snapshot, term)),
                    positive: projected.positive == polarity,
                })
            })
            .collect();
        assert_eq!(&*record.clause, expected);
    }
}

fn assert_ordered_orbit(
    sink: &RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
    dag: &Dag,
) {
    let capture = &sink.structural_capture;
    let records = capture.introductions();
    let owned: Vec<_> = records
        .iter()
        .filter_map(|r| match r {
            IntroductionRecipe::Orbit(w) => Some(w),
            _ => None,
        })
        .collect();
    let (breaking, witnesses) =
        symmetry::symmetry_breaking_with_witnesses(dag, &symmetry::SymmetryBudget::default());
    assert_eq!(owned.len(), breaking.clauses.len());
    let original = |id| CapturedTerm::Original(snapshot.ir_id(dag.node(id).term).unwrap());
    let mut block = 0;
    for (i, ((record, pairs), witness)) in owned
        .iter()
        .zip(&breaking.clauses)
        .zip(&witnesses)
        .enumerate()
    {
        let witness = witness.as_ref().unwrap();
        if record.position == 0 && i > 0 {
            block += 1;
        }
        assert_eq!(record.block, block);
        assert_eq!(record.position, witness.position);
        let members: Vec<_> = witness.members.iter().map(|&id| original(id)).collect();
        assert_eq!(&*record.members, members);
        let mut transposition = members.clone();
        transposition.swap(0, 1);
        assert_eq!(&*record.transposition, transposition);
        let cycle: Vec<_> = (0..members.len())
            .map(|i| members[(i + members.len() - 1) % members.len()])
            .collect();
        assert_eq!(&*record.cycle, cycle);
        assert_eq!(record.fresh, original(witness.fresh));
        assert_eq!(record.candidate, original(pairs.value()[0].0));
        assert_eq!(record.clause.len(), pairs.value().len());
        let mut expected_pairs = pairs.value().clone();
        expected_pairs.sort_by_key(|(_, r)| witness.members.iter().position(|m| m == r));
        for (literal, (left, right)) in record.clause.iter().zip(expected_pairs) {
            assert!(literal.positive);
            let CapturedAtom::Term(CapturedTerm::Derived(premise)) = literal.atom else {
                panic!("owned equality premise")
            };
            assert!(
                matches!(&records[premise],IntroductionRecipe::Term {operator:Operator::Equal,arguments,..} if **arguments==[original(left),original(right)])
            );
        }
        let (occurrence, path) =
            symmetry_range_occurrence(snapshot, dag.node(witness.range).term).unwrap();
        let range = match &records[record.range_premise] {
            IntroductionRecipe::OriginalRoot {
                occurrence: o,
                term,
            } => {
                assert_eq!(*o, occurrence);
                assert!(path.is_empty());
                *term
            }
            IntroductionRecipe::Conjunct {
                premise,
                path: p,
                term,
            } => {
                assert_eq!(&**p, &*path);
                assert!(
                    matches!(&records[*premise],IntroductionRecipe::OriginalRoot {occurrence:o,..} if *o==occurrence)
                );
                *term
            }
            _ => panic!("range dependency"),
        };
        assert_eq!(range, original(witness.range));
    }
}

#[test]
fn retained_capture_conjunct_range_keeps_real_path() {
    let _recording = super::super::enable_history_recording();
    let (_session,snapshot,control)=prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.solver.certificate.ready_for_search());
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    assert!(records
        .iter()
        .any(|r| matches!(r,IntroductionRecipe::Conjunct {path,..} if !path.is_empty())));
    complete_capture_count(&encoder.solver.certificate);
    assert_ordered_orbit(&encoder.solver.certificate, &snapshot, &dag);
}

#[test]
fn retained_capture_deleted_off_dag_prerequisites_remain_owned() {
    let _recording = super::super::enable_history_recording();
    let (mut session,snapshot,control)=prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(define-fun old () Bool (xor (not p) q r))(check-sat-assuming (old))");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let sink = &mut encoder.solver.certificate;
    let parents: Vec<_> = sink
        .consumed()
        .iter()
        .zip(sink.sources())
        .filter_map(|((id, _), source)| (*source == ClauseSource::BooleanDefinition).then_some(*id))
        .collect();
    assert!(!parents.is_empty());
    let expected: Vec<_> = sink
        .consumed()
        .iter()
        .zip(sink.sources())
        .filter_map(|((_, body), source)| {
            (*source == ClauseSource::BooleanDefinition).then_some(body.clone())
        })
        .collect();
    let captured: Vec<_> = sink
        .structural_capture
        .introductions()
        .iter()
        .filter_map(|r| match r {
            IntroductionRecipe::DefaultEncoding { clauses, .. } => Some(clauses),
            _ => None,
        })
        .flatten()
        .map(|c| c.to_vec())
        .collect();
    assert_eq!(captured, expected);
    complete_capture_count(sink);
    assert!(encoder
        .solver
        .consumers_for_test()
        .iter()
        .any(|c| c.location.0 == "original"));
    let before = encoder.solver.deleted_originals_for_test();
    encoder.solver.remove_encoding_clauses_for_test(None);
    assert!(encoder.solver.deleted_originals_for_test() > before);
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    drop(encoder);
    drop(dag);
    assert!(capture.binding().matches_snapshot(&snapshot));
    let (next, next_control) = append_prepared(&mut session, "(check-sat)");
    let next_dag = Dag::build(&next, &next_control).unwrap();
    let old = snapshot.assumptions()[0].term;
    assert!(
        (0..next_dag.len() as u32).all(|i| next_dag.node(i).term != old),
        "prerequisite outside the current DAG"
    );
    assert!(
        super::structural_capture_tests::rebuild_owned_introductions::<sat::certificate::NoLrat>(
            &snapshot,
            &capture,
            UnsatEvidenceLevel::Lemma
        ) > 3
    );
}

#[test]
fn retained_capture_scoped_directional_alias_definitions_own_support_and_assumptions() {
    let _recording = super::super::enable_history_recording();
    let (_session,snapshot,control)=prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat-assuming ((not q)))");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let assertion = encoder
        .solver
        .artifact_metadata(encoder.assertion_artifacts[0])
        .unwrap();
    let assumption = dag.assumption_metadata(0);
    let metadata = assertion.compose(assumption).unwrap();
    let original = TermRef::Original(snapshot.assertions()[0].term);
    let physical = encoder
        .solver
        .certificate
        .sat_terms
        .iter()
        .enumerate()
        .find_map(|(v, t)| (*t == Some((original, true))).then_some(Var(v as u32).pos()))
        .unwrap();
    {
        let direction = DefinitionDirection::Both;
        let sink = &mut encoder.solver.certificate;
        let term = sink
            .fresh_boolean(
                &snapshot,
                FreshBoolean {
                    operator: Operator::Not,
                    arguments: Box::new([original]),
                },
            )
            .unwrap();
        assert!(sink.default_definition(
            &snapshot,
            DefaultDefinition {
                term,
                lit: !physical,
                auxiliaries: &[],
                direction,
                clauses: &mut Vec::new()
            },
            &metadata
        ));
        let records = sink.structural_capture.introductions();
        let IntroductionRecipe::DefaultEncoding {
            scope,
            direction: d,
            clauses,
            ..
        } = records.last().unwrap()
        else {
            panic!("real default-definition acceptance")
        };
        assert_eq!(*d, direction);
        assert!(clauses.is_empty());
        assert_eq!(
            sink.structural_capture.metadata()[&(records.len() - 1)],
            metadata
        );
        let IntroductionRecipe::Scope {
            support,
            assumptions,
        } = &records[*scope]
        else {
            panic!("owned prerequisite scope")
        };
        assert_eq!(&**support, &[snapshot.assertions()[0].id]);
        assert_eq!(assumptions.len(), 1);
        assert_eq!(assumptions[0].ordinal, 0);
        assert!(assumptions[0].negated);
        assert_eq!(
            assumptions[0].term,
            CapturedTerm::Original(snapshot.ir_id(snapshot.assumptions()[0].term).unwrap())
        );
        assert_eq!(
            assumptions[0].atom,
            CapturedTerm::Original(snapshot.ir_id(snapshot.assumptions()[0].atom).unwrap())
        );
    }
    complete_capture_count(&encoder.solver.certificate);
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    drop(encoder);
    assert!(
        super::structural_capture_tests::rebuild_owned_introductions::<sat::certificate::NoLrat>(
            &snapshot,
            &capture,
            UnsatEvidenceLevel::Lemma
        ) > 3
    );
}

#[test]
fn retained_capture_orbit_negated_member_signs_match_emitted_state() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)
         (declare-const a U)(declare-const b U)(declare-const c U)
         (declare-const x U)(declare-const y U)(declare-const p Bool)(assert p)
         (assert (or (not (= x a)) (not (= x b)) (not (= x c))))
         (assert (or (= x a) (= x b) (= x c)))
         (assert (or (= x a) (= x b) (= x c)))
         (assert (or (= y a) (= y b) (= y c)))
         (assert (not (= x y)))
         (check-sat-assuming (p p))",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let count = encoder.assert_symmetry_breaking();
    assert!(count > 0);
    let sink = &encoder.solver.certificate;
    let capture = &sink.structural_capture;
    let orbit_recipes: Vec<usize> = (0..capture.introductions().len())
        .filter(|&i| matches!(&capture.introductions()[i], IntroductionRecipe::Orbit(_)))
        .collect();
    assert_eq!(orbit_recipes.len(), count);
    let mut negated_seen = 0;
    for recipe in &orbit_recipes {
        let IntroductionRecipe::Orbit(orbit) = &capture.introductions()[*recipe] else {
            unreachable!()
        };
        assert!(orbit.members.len() >= 3, "non-trivial cycle");
        let captured = capture
            .clauses()
            .iter()
            .enumerate()
            .find(|(_, c)| c.record == *recipe)
            .expect("orbit clause captured");
        let body = &sink.consumed()[captured.0].1;
        assert_eq!(orbit.clause.len(), body.len());
        for (literal, &emitted) in orbit.clause.iter().zip(body) {
            assert!(literal.positive, "orbit clause sign recorded as used");
            let CapturedAtom::Term(CapturedTerm::Derived(premise)) = literal.atom else {
                panic!("orbit premise is a fresh equality")
            };
            match &capture.introductions()[premise] {
                IntroductionRecipe::Alias {
                    literal: alias_lit, ..
                }
                | IntroductionRecipe::EqualityAlias {
                    literal: alias_lit, ..
                } => {
                    assert_eq!(
                        *alias_lit, emitted,
                        "recorded atom literal is the emitted one"
                    );
                    let (_, polarity) = sink.sat_terms[alias_lit.var().0 as usize].unwrap();
                    assert_eq!(!alias_lit.is_negated(), polarity);
                    negated_seen += usize::from(alias_lit.is_negated());
                }
                IntroductionRecipe::Term {
                    operator,
                    arguments,
                    ..
                } => {
                    assert_eq!(*operator, Operator::Equal);
                    assert!(arguments
                        .iter()
                        .all(|a| matches!(a, CapturedTerm::Original(_))));
                    let (_, polarity) = sink.sat_terms[emitted.var().0 as usize].unwrap();
                    assert!(polarity && !emitted.is_negated());
                }
                other => panic!("orbit premise kind {other:?}"),
            }
        }
    }
    assert_eq!(negated_seen, 0, "orbit pair atoms are emitted positive");
    complete_capture_count(&encoder.solver.certificate);
}

#[test]
fn retained_capture_theory_records_cover_multi_step_kernel_conflicts() {
    let _recording = super::super::enable_history_recording();
    for (multi_step, body) in [
        (
            true,
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun gab () Bool (= (g (f a)) (g (f b))))(check-sat-assuming (ab (not gab)))",
        ),
        (
            false,
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const r Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))",
        ),
        (
            false,
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (Bool) U)(assert (distinct (f (= a b)) (f (= b a))))(check-sat)",
        ),
    ] {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        let (_answer, sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(!sink.transient_theory_payloads().is_empty());
        let capture = &sink.structural_capture;
        let multi: Vec<&[CapturedUfStep]> = capture
            .observed_introductions()
            .filter_map(|r| match r {
                IntroductionRecipe::Theory(t) => Some(&*t.steps),
                _ => None,
            })
            .collect();
        assert!(!multi.is_empty());
        if multi_step {
            assert!(
                multi.iter().any(|steps| steps.len() >= 2),
                "nested application kernel conflict keeps its multi-step order"
            );
        }
        assert_ordered_theory(&sink, &snapshot);
    }
}

fn rebuild_after_disposal(
    mut encoder: Encoder<'_, RetainedCheckingCertificate<'_>>,
    snapshot: &QuerySnapshot,
) -> (usize, usize) {
    let sink = &encoder.solver.certificate;
    complete_capture_count(sink);
    let before = sink.checker.emitted_step_count() as usize
        - sink.structural_capture.dead_records()
        - sink.structural_capture.never_stored_submissions();
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    encoder.solver.certificate.sat_terms.fill(None);
    encoder.solver.certificate.equality_lits.clear();
    drop(encoder);
    let count = super::structural_capture_tests::rebuild_owned_introductions::<
        sat::certificate::NoLrat,
    >(snapshot, &capture, UnsatEvidenceLevel::Lemma);
    (count, before)
}

fn rebuild_sink_after_disposal(
    sink: &mut RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
) -> (usize, usize) {
    complete_capture_count(sink);
    let before = sink.checker.emitted_step_count() as usize
        - sink.structural_capture.dead_records()
        - sink.structural_capture.never_stored_submissions();
    let mut capture = std::mem::take(&mut sink.structural_capture);
    capture.discard_fresh_index_for_test();
    sink.sat_terms.fill(None);
    sink.equality_lits.clear();
    let count = super::structural_capture_tests::rebuild_owned_introductions::<
        sat::certificate::NoLrat,
    >(snapshot, &capture, UnsatEvidenceLevel::Lemma);
    (count, before)
}

#[test]
fn rebuild_owned_roots_and_conjuncts_after_index_and_mirrors_destroyed() {
    let _recording = super::super::enable_history_recording();
    for (script, first) in [
        (
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert true)(assert (and p (or p q)))(assert p)(assert p)(check-sat-assuming (q))",
            true,
        ),
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)",
            false,
        ),
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        encoder.encode(&control).unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        let records = encoder.solver.certificate.structural_capture.introductions();
        assert!(
            records
                .iter()
                .any(|record| {
                    matches!(record, IntroductionRecipe::Root {
                        lowered: true,
                        ..
                    })
                }),
            "lowered root"
        );
        if first {
            assert!(
                records.iter().any(|record| {
                    matches!(record, IntroductionRecipe::Root {
                        clauses,
                        ..
                    } if clauses.is_empty())
                }),
                "empty lowering"
            );
            let mut seen: FxHashMap<Lit, u32> = FxHashMap::default();
            for record in records {
                if let IntroductionRecipe::Root { clauses, .. } = record {
                    for clause in clauses {
                        for &literal in clause {
                            *seen.entry(literal).or_insert(0) += 1;
                        }
                    }
                }
            }
            assert!(seen.values().any(|count| *count >= 2), "duplicate occurrence");
        }
        let (count, before) = rebuild_after_disposal(encoder, &snapshot);
        assert_eq!(count, before);
    }
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.solver.certificate.ready_for_search());
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    assert!(
        records
            .iter()
            .any(|record| matches!(record, IntroductionRecipe::OriginalRoot { .. })),
        "owned original root"
    );
    assert!(
        records.iter().any(|record| {
            matches!(record, IntroductionRecipe::Conjunct {
                path,
                ..
            } if !path.is_empty())
        }),
        "owned conjunct range"
    );
    let (count, before) = rebuild_after_disposal(encoder, &snapshot);
    assert_eq!(count, before);
}

#[test]
fn rebuild_owned_ite_proxy_and_implied_equality_after_index_and_mirrors_destroyed() {
    let _recording = super::super::enable_history_recording();
    for (script, expected) in [
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(check-sat)",
            &["TermIte", "Proxy"] as &[&str],
        ),
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
            &["ImpliedEquality"] as &[&str],
        ),
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat)",
            &["ImpliedEquality"] as &[&str],
        ),
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        encoder.encode(&control).unwrap();
        encoder.assert_implied_equalities().unwrap();
        assert!(
            encoder.solver.certificate.ready_for_search(),
            "{:?}",
            encoder.solver.certificate.failure
        );
        let records = encoder.solver.certificate.structural_capture.introductions();
        for kind in expected {
            assert!(
                records
                    .iter()
                    .any(|record| {
                        matches!(
                            (record, *kind),
                            (IntroductionRecipe::TermIte { .. }, "TermIte")
                                | (IntroductionRecipe::Proxy { .. }, "Proxy")
                                | (IntroductionRecipe::ImpliedEquality { .. }, "ImpliedEquality")
                        )
                    }),
                "{kind} record"
            );
        }
        if expected.contains(&"ImpliedEquality") {
            assert_source_scoped_implied_equalities(&encoder.solver.certificate, &snapshot);
        }
        let (count, before) = rebuild_after_disposal(encoder, &snapshot);
        assert_eq!(count, before);
    }
}

#[test]
fn rebuild_owned_orbit_blocks_after_index_and_mirrors_destroyed() {
    let _recording = super::super::enable_history_recording();
    let mut saw_continuation = false;
    for &(_, body, _) in cases::SYMMETRY_CASES {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        encoder.encode(&control).unwrap();
        assert!(encoder.assert_symmetry_breaking() > 0);
        assert!(encoder.solver.certificate.ready_for_search());
        let records = encoder
            .solver
            .certificate
            .structural_capture
            .introductions();
        for record in records {
            let IntroductionRecipe::Orbit(witness) = record else {
                continue;
            };
            if witness.position > 0 {
                saw_continuation = true;
            }
            match &records[witness.range_premise] {
                IntroductionRecipe::OriginalRoot { .. } => {}
                IntroductionRecipe::Conjunct { .. } => {}
                other => panic!("range premise must be owned: {other:?}"),
            }
        }
        let (count, before) = rebuild_after_disposal(encoder, &snapshot);
        assert_eq!(count, before);
    }
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    let records = encoder
        .solver
        .certificate
        .structural_capture
        .introductions();
    for record in records {
        let IntroductionRecipe::Orbit(witness) = record else {
            continue;
        };
        assert!(
            matches!(
                &records[witness.range_premise],
                IntroductionRecipe::Conjunct { .. }
            ),
            "conjunct range premise"
        );
    }
    let (count, before) = rebuild_after_disposal(encoder, &snapshot);
    assert_eq!(count, before);
    assert!(
        saw_continuation,
        "more than one position across the symmetric cases"
    );
}

#[test]
fn rebuild_owned_ordered_theory_after_index_and_mirrors_destroyed() {
    let _recording = super::super::enable_history_recording();
    let mut saw_nested = false;
    let mut saw_congruence = false;
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun g (Bool) U)(assert (= a b))(assert (distinct (g (= a c)) (g (= b c))))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(assert (or (= b a) (= c a)))(assert (distinct (f a) (f b)))(assert (distinct (f a) (f c)))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (or (= a c) (= b c)))(assert (not (= a c)))(assert (not (= b c)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        let (answer, mut sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        let records = sink.structural_capture.introductions();
        for record in records {
            if let IntroductionRecipe::Theory(witness) = record {
                saw_congruence |= witness
                    .steps
                    .iter()
                    .any(|step| matches!(step, CapturedUfStep::Congruence { .. }));
                saw_nested |= witness
                    .literals
                    .iter()
                    .any(|node| matches!(node, CapturedUfNode::Equality(_)));
            }
        }
        let (count, before) = rebuild_sink_after_disposal(&mut sink, &snapshot);
        assert_eq!(count, before);
    }
    assert!(saw_congruence, "congruence step from a real conflict");
    assert!(saw_nested, "nested equality literal");
}

#[test]
fn rebuild_owned_trusted_learned_and_final_after_real_search() {
    let _recording = super::super::enable_history_recording();
    let mut saw_learned = false;
    with_stored_learned_capture(|snapshot, _control, sink| {
        saw_learned |= sink.structural_capture.introductions().iter().any(|record|
            matches!(record, IntroductionRecipe::TrustedLearned { clause, .. } if !clause.is_empty()));
        let (count, before) = rebuild_sink_after_disposal(sink, snapshot);
        assert_eq!(count, before);
    });
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        let (answer, mut sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        let records = sink.structural_capture.introductions();
        saw_learned |= records
            .iter()
            .any(|record| matches!(record, IntroductionRecipe::TrustedLearned {
                clause,
                ..
            } if !clause.is_empty()));
        assert!(
            matches!(records.last().unwrap(), IntroductionRecipe::Final { .. }),
            "final conflict closes the proof"
        );
        assert!(
            !records
                .iter()
                .any(|record| matches!(record, IntroductionRecipe::Delete { .. })),
            "real search emits no Delete record"
        );
        let (count, before) = rebuild_sink_after_disposal(&mut sink, &snapshot);
        assert_eq!(count, before);
    }
    assert!(saw_learned, "search learned a clause");
}

pub(super) fn with_stored_learned_capture(
    inspect: impl FnOnce(&QuerySnapshot, &CheckControl, &mut RetainedCheckingCertificate<'_>),
) {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const escape Bool)(assert (or escape (and p (and (or (not p) q) (or (not p) (not q))))))(assert (or escape (and u (and (or (not u) v) (or (not u) (not v))))))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
    inspect(&snapshot, &control, &mut encoder.solver.certificate);
}
#[test]
fn retained_capture_trusted_learned_clause_equals_the_submitted_clause() {
    let _recording = super::super::enable_history_recording();
    let mut saw_multi_literal_learned = false;
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        let (answer, sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        // Independent source: the certificate's own `record_history` log of the raw
        // transient evidence it was given, recorded at `check_transient` entry before
        // the projection `check_transient` itself applies; one entry per submitted
        // clause, in submission order. The producer here is `NoLrat`, so every
        // non-theory entry is a `TrustedLearnedClause` submission (Delete submissions
        // carry `P::ENABLED` proof clauses and cannot occur).
        let submitted: Vec<Vec<(u32, bool)>> = sink
            .transient_raw()
            .iter()
            .filter(|(_, _, theory)| !theory)
            .map(|(_, raw, _)| {
                raw.iter()
                    .filter_map(|&lit| match sink.project_literal(lit) {
                        Ok(Some(_)) => Some((lit.variable, lit.positive)),
                        Ok(None) => None,
                        Err(error) => panic!("submitted literal unprojectable: {error:?}"),
                    })
                    .collect()
            })
            .collect();
        let capture = &sink.structural_capture;
        let term_index: Vec<(CapturedTerm, (u32, bool))> = sink
            .sat_terms
            .iter()
            .enumerate()
            .filter_map(|(variable, entry)| {
                let (term, polarity) = *entry.as_ref()?;
                Some((
                    capture.original_term(&snapshot, term),
                    (variable as u32, polarity),
                ))
            })
            .collect();
        let captured: Vec<Vec<(u32, bool)>> = capture
            .observed_introductions()
            .filter_map(|record| {
                let IntroductionRecipe::TrustedLearned { clause, .. } = record else {
                    return None;
                };
                Some(
                    clause
                        .iter()
                        .map(|literal| match literal.atom {
                            CapturedAtom::SatVariable(Var(variable)) => {
                                (variable, literal.positive)
                            }
                            CapturedAtom::Term(term) => {
                                let (variable, polarity) = term_index
                                    .iter()
                                    .find(|(owned, _)| *owned == term)
                                    .map(|(_, entry)| *entry)
                                    .unwrap_or_else(|| {
                                        panic!(
                                            "trusted learned literal {literal:?} has no registered SAT variable"
                                        )
                                    });
                                (variable, literal.positive ^ !polarity)
                            }
                        })
                        .collect(),
                )
            })
            .collect();
        // `final_conflict` (encode.rs) submits an empty trusted learned clause
        // directly as the final conflict's premise, bypassing `check_transient` so it
        // never reaches `transient_raw`. That is the only learned clause the capture may
        // hold without a submission: it must appear at most once, as the last record,
        // and be empty.
        let (records, has_final_bridge) = if captured
            .last()
            .is_some_and(|clause| clause.is_empty())
        {
            (&captured[..captured.len() - 1], true)
        } else {
            (captured.as_slice(), false)
        };
        assert_eq!(
            records.len(),
            submitted.len(),
            "one captured record per submitted learned clause: submitted={submitted:?} captured={records:?} final_bridge={has_final_bridge}"
        );
        for (index, (record, clause)) in records.iter().zip(&submitted).enumerate() {
            assert_eq!(
                record, clause,
                "captured learned clause {index} diverges from the clause the checker was given: captured={record:?} submitted={clause:?}"
            );
        }
        saw_multi_literal_learned |= submitted.iter().any(|clause| clause.len() >= 2);
    }
    assert!(
        saw_multi_literal_learned,
        "at least one submitted learned clause has two or more literals, so sign and membership are both exercised"
    );
}

/// The switch is sampled when the certificate is built, not when it is read:
/// arming the opt-in only after construction leaves the certificate built
/// without it, so the read still panics.
#[test]
#[should_panic(expected = "history recording was never enabled for this certificate")]
fn late_opt_in_does_not_enable_history_recording() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let _recording = super::super::enable_history_recording();
    let (_answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    certificate.consumed();
}

/// The twin: the guard is taken before the certificate is built and dropped
/// before the read — the read still succeeds on a non-empty buffer, so the
/// switch is the construction-time snapshot, not a live read of the thread.
#[test]
fn guard_dropped_before_the_read_still_reads_the_recorded_buffers() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = {
        let _recording = super::super::enable_history_recording();
        let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        let (_answer, certificate) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        certificate
    };
    assert!(
        !certificate.consumed().is_empty(),
        "the search accepted clauses while the guard was held"
    );
}
struct CertFingerprint {
    emitted: u32,
    dropped: u32,
    live: usize,
    certified: Option<UnsatEvidenceLevel>,
    final_clauses: FxHashMap<Vec<Lit>, usize>,
    consumed: FxHashMap<Vec<Lit>, usize>,
}

fn certificate_fingerprint(cert: &RetainedCheckingCertificate<'_>) -> CertFingerprint {
    complete_capture_count(cert);
    let mut final_clauses = FxHashMap::default();
    for (key, handles) in cert.accepted_clauses.iter() {
        *final_clauses.entry(key.clone()).or_insert(0) += handles.len();
    }
    let mut consumed = FxHashMap::default();
    for (_, clause) in cert.consumed().iter() {
        let mut canonical = clause.clone();
        canonical.sort_unstable();
        canonical.dedup();
        *consumed.entry(canonical).or_insert(0) += 1;
    }
    CertFingerprint {
        emitted: cert.checker.emitted_step_count(),
        dropped: (cert.structural_capture.dead_records()
            + cert.structural_capture.never_stored_submissions()) as u32,
        live: cert.checker.live_step_count(),
        certified: cert.checker.certified_level(),
        final_clauses,
        consumed,
    }
}

fn rebuild_summary_after_disposal(
    mut encoder: Encoder<'_, RetainedCheckingCertificate<'_>>,
    snapshot: &QuerySnapshot,
) -> super::structural_capture_tests::RebuildSummary {
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    encoder.solver.certificate.sat_terms.fill(None);
    encoder.solver.certificate.equality_lits.clear();
    drop(encoder);
    super::structural_capture_tests::rebuild_owned_introductions_summary(snapshot, &capture)
}

fn rebuild_sink_summary_after_disposal(
    sink: &mut RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
) -> super::structural_capture_tests::RebuildSummary {
    let mut capture = std::mem::take(&mut sink.structural_capture);
    capture.discard_fresh_index_for_test();
    sink.sat_terms.fill(None);
    sink.equality_lits.clear();
    super::structural_capture_tests::rebuild_owned_introductions_summary(snapshot, &capture)
}

fn assert_rebuild_matches_original(
    original: &CertFingerprint,
    summary: &super::structural_capture_tests::RebuildSummary,
) {
    assert_eq!(
        summary.len + original.dropped as usize,
        original.emitted as usize,
        "accepted step count equals the original certificate's emitted steps"
    );
    assert_eq!(
        summary.emitted + original.dropped,
        original.emitted + 1,
        "rebuilt step count differs only by the namespace-shift term"
    );
    assert_eq!(
        summary.live, summary.emitted as usize,
        "the rebuild performs no deletions (these captures hold no Delete record)"
    );
    assert!(
        original.live <= original.emitted as usize,
        "the original may have deleted steps during search ({} live of {} emitted)",
        original.live,
        original.emitted
    );
    assert_eq!(summary.certified, original.certified, "certified level");
    let inverse: FxHashMap<Var, Var> = summary
        .var_map
        .iter()
        .map(|(old, new)| (*new, *old))
        .collect();
    let canonical = |key: &Vec<Lit>| {
        let mut key: Vec<Lit> = key
            .iter()
            .map(|literal| inverse[&literal.var()].lit(literal.is_negated()))
            .collect();
        key.sort_unstable();
        key.dedup();
        key
    };
    let mut rebuilt = FxHashMap::default();
    for (key, count) in summary.clauses.iter() {
        *rebuilt.entry(canonical(key)).or_insert(0) += count;
    }
    assert_eq!(
        rebuilt,
        original.consumed,
        "multiset of accepted clauses: rebuild equals the original's full clause history modulo the variable map"
    );
    for (key, count) in original.final_clauses.iter() {
        assert!(
            original
                .consumed
                .get(key)
                .is_some_and(|total| *total >= *count),
            "final-state clause {key:?} missing from the clause history"
        );
    }
}

#[test]
fn rebuild_compared_roots_and_conjuncts_match_original_certificate() {
    let _recording = super::super::enable_history_recording();
    for (script, symmetry) in [
        (
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert true)(assert (and p (or p q)))(assert p)(assert p)(check-sat-assuming (q))",
            false,
        ),
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (not (not p)))(assert (= a a))(assert (or (= a b) (= b a)))(check-sat)",
            false,
        ),
        (
            "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))(check-sat)",
            true,
        ),
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        encoder.encode(&control).unwrap();
        if symmetry {
            assert!(encoder.assert_symmetry_breaking() > 0);
        }
        assert!(encoder.solver.certificate.ready_for_search());
        let original = certificate_fingerprint(&encoder.solver.certificate);
        let summary = rebuild_summary_after_disposal(encoder, &snapshot);
        assert_rebuild_matches_original(&original, &summary);
    }
}

#[test]
fn rebuild_compared_ite_proxy_and_implied_equality_match_original_certificate() {
    let _recording = super::super::enable_history_recording();
    for script in [
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (ite p a b) (f (not q))))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat-assuming (p))",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        encoder.encode(&control).unwrap();
        encoder.assert_implied_equalities().unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        let original = certificate_fingerprint(&encoder.solver.certificate);
        let summary = rebuild_summary_after_disposal(encoder, &snapshot);
        assert_rebuild_matches_original(&original, &summary);
    }
}

#[test]
fn rebuild_compared_orbit_blocks_match_original_certificate() {
    let _recording = super::super::enable_history_recording();
    for body in cases::SYMMETRY_CASES
        .iter()
        .map(|&(_, body, _)| body)
        .chain(std::iter::once(
            "(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (and (distinct a b c) (or (= (f c) a) (= (f c) b) (= (f c) c)) (or (= (f a) a) (= (f a) b) (= (f a) c)) (or (= (f b) a) (= (f b) b) (= (f b) c))))",
        ))
    {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        encoder.encode(&control).unwrap();
        assert!(encoder.assert_symmetry_breaking() > 0);
        assert!(encoder.solver.certificate.ready_for_search());
        let original = certificate_fingerprint(&encoder.solver.certificate);
        let summary = rebuild_summary_after_disposal(encoder, &snapshot);
        assert_rebuild_matches_original(&original, &summary);
    }
}

#[test]
fn rebuild_compared_ordered_theory_matches_original_certificate() {
    let _recording = super::super::enable_history_recording();
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun g (Bool) U)(assert (= a b))(assert (distinct (g (= a c)) (g (= b c))))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(assert (or (= b a) (= c a)))(assert (distinct (f a) (f b)))(assert (distinct (f a) (f c)))(check-sat)",
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (or (= a c) (= b c)))(assert (not (= a c)))(assert (not (= b c)))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        let (answer, mut sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        let original = certificate_fingerprint(&sink);
        let summary = rebuild_sink_summary_after_disposal(&mut sink, &snapshot);
        assert_rebuild_matches_original(&original, &summary);
    }
}

#[test]
fn rebuild_compared_trusted_learned_and_final_match_original_certificate() {
    let _recording = super::super::enable_history_recording();
    for body in [
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(define-fun fac () Bool (= (f a) (f c)))(check-sat-assuming (ab bc (not fac)))",
        "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let encoder =
            checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
                &snapshot,
                &control,
                &dag,
            );
        let (answer, mut sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(matches!(answer, EngineAnswer::Unsat(_)), "{:?}", sink.failure);
        let original = certificate_fingerprint(&sink);
        let summary = rebuild_sink_summary_after_disposal(&mut sink, &snapshot);
        assert_rebuild_matches_original(&original, &summary);
    }
}

#[test]
fn review_namespace_shift_variants_are_rejected() {
    let (_session, snapshot, _control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(check-sat)");
    let mut rebuilt = CheckingCertificate::new(&snapshot);
    // A known bool term (fresh bool-const, submitted) to bind atoms to.
    let known = rebuilt
        .fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(false),
            Box::new([]),
        )
        .expect("namespace term");
    // (1) Variable shift: the checker assigns SAT variables in strict order
    //     (checker.rs check_sat_atom: variable == next_sat_variable).
    let step = rebuilt.builder.step(CertificateRule::SatAtom {
        variable: 0,
        term: known,
    });
    assert!(rebuilt.submit(step).is_some(), "in-order variable accepted");
    let step = rebuilt.builder.step(CertificateRule::SatAtom {
        variable: 5,
        term: known,
    });
    assert!(
        rebuilt.submit(step).is_none(),
        "out-of-order (captured-style) variable rejected"
    );
}

type FullRetainedCertificate<'a> = CheckingCertificate<
    'a,
    sat::certificate::ProofIds,
    super::super::super::retained::RetainedTables,
>;

fn rebuild_proofids_summary_after_disposal(
    sink: &mut FullRetainedCertificate<'_>,
    snapshot: &QuerySnapshot,
) -> super::structural_capture_tests::RebuildSummary {
    let mut capture = std::mem::take(&mut sink.structural_capture);
    capture.discard_fresh_index_for_test();
    sink.sat_terms.fill(None);
    sink.equality_lits.clear();
    super::structural_capture_tests::rebuild_owned_introductions_full_summary::<
        sat::certificate::ProofIds,
    >(snapshot, &capture, UnsatEvidenceLevel::Full)
}

/// The literal count of the clause record `emitter` emitted at position `ordinal`.
/// `assert_delete_records_consistent` proves the record is one of these clause-emitting kinds.
fn delete_clause_literals(records: &[IntroductionRecipe], emitter: usize, ordinal: u32) -> usize {
    match &records[emitter] {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. } => clauses[ordinal as usize].len(),
        IntroductionRecipe::TrustedLearned { clause, .. } => clause.len(),
        IntroductionRecipe::ImpliedEquality { clause, .. } => clause.len(),
        _ => panic!("Delete names a record that emitted no clause"),
    }
}

/// The literal count each recorded `Delete` deleted: the original certificate's own
/// deletion history, one entry per `Delete` record in record order.
fn recorded_delete_literals(records: &[IntroductionRecipe]) -> Vec<usize> {
    records
        .iter()
        .filter_map(|record| match record {
            IntroductionRecipe::Delete { clauses } => Some(
                clauses
                    .iter()
                    .map(|&(emitter, ordinal)| delete_clause_literals(records, emitter, ordinal))
                    .sum::<usize>(),
            ),
            _ => None,
        })
        .collect()
}

/// Every `Delete` record's `(record, ordinal)` pair must name an earlier clause-emitting
/// record with that many clauses, and every step index an earlier non-Delete record.
fn assert_delete_records_consistent(records: &[IntroductionRecipe]) {
    let clause_capacity = |record: &IntroductionRecipe| -> Option<usize> {
        match record {
            IntroductionRecipe::Root { clauses, .. }
            | IntroductionRecipe::Definition { clauses, .. }
            | IntroductionRecipe::DefaultEncoding { clauses, .. }
            | IntroductionRecipe::TermIte { clauses, .. }
            | IntroductionRecipe::Proxy { clauses, .. } => Some(clauses.len()),
            IntroductionRecipe::TrustedLearned { clause, .. } => {
                Some(usize::from(!clause.is_empty()))
            }
            IntroductionRecipe::ImpliedEquality { clause, .. } => {
                Some(usize::from(!clause.is_empty()))
            }
            _ => None,
        }
    };
    for (index, record) in records.iter().enumerate() {
        let IntroductionRecipe::Delete { clauses } = record else {
            continue;
        };
        assert!(
            !clauses.is_empty(),
            "Delete {index} names nothing to delete"
        );
        for &(emitter, ordinal) in clauses {
            assert!(
                emitter < index,
                "clause ({emitter}, {ordinal}) of Delete {index} names a later record"
            );
            assert!(
                !matches!(&records[emitter], IntroductionRecipe::Delete { .. }),
                "clause ({emitter}, {ordinal}) of Delete {index} names another Delete"
            );
            assert!(
                clause_capacity(&records[emitter])
                    .is_some_and(|capacity| ordinal < capacity as u32),
                "clause ({emitter}, {ordinal}) of Delete {index} names a record that emitted no such clause"
            );
        }
    }
}

#[test]
fn rebuild_owned_delete_records_after_normalization_deletion() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert p)(assert (or p q))(assert (or r q))(assert s)(assert (not s))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = FullRetainedCertificate::with_level(&snapshot, UnsatEvidenceLevel::Full);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    let start = Instant::now();
    let mut stats = EngineStats::default();
    let (answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut Instant::now(),
    );
    eprintln!(
        "c2xdel normalization wall={:?} conflicts={} learned={} reductions={} records={} deletes={} deleted_clauses={}",
        start.elapsed(),
        stats.sat.conflicts,
        stats.sat.learned_clauses,
        stats.sat.reductions,
        sink.structural_capture.introductions().len(),
        sink
            .structural_capture
            .introductions()
            .iter()
            .filter(|record| matches!(record, IntroductionRecipe::Delete { .. }))
            .count(),
        sink.structural_capture
            .introductions()
            .iter()
            .filter_map(|record| match record {
                IntroductionRecipe::Delete { clauses, .. } => Some(clauses.len()),
                _ => None,
            })
            .sum::<usize>(),
    );
    // The capture aborts when a deletion premise has no captured recipe, so the answer is
    // Incomplete, not Unsat.
    assert!(
        matches!(&answer, EngineAnswer::Incomplete),
        "answer: sat={} unsat={} rejected={} stopped={} cert={} incomp={}",
        matches!(&answer, EngineAnswer::Sat(_)),
        matches!(&answer, EngineAnswer::Unsat(_)),
        matches!(&answer, EngineAnswer::Rejected(_)),
        matches!(&answer, EngineAnswer::Stopped(_)),
        matches!(&answer, EngineAnswer::CertificateFailure(_)),
        matches!(&answer, EngineAnswer::Incomplete),
    );
    assert_eq!(
        sink.structural_capture.failure(),
        Some(crate::engine::retained::ReplayIncompatibility::MissingRecipe)
    );
    let records = sink.structural_capture.introductions();
    let record_count = records.len();
    let deletes: Vec<_> = records
        .iter()
        .enumerate()
        .filter(|(_, record)| matches!(record, IntroductionRecipe::Delete { .. }))
        .collect();
    assert!(
        !deletes.is_empty(),
        "normalization deletion produced no Delete record"
    );
    assert_delete_records_consistent(records);
    // The original certificate applied these deletions when it accepted each Delete
    // record; replaying the records must make the fresh checker delete exactly the
    // same literals, per record.
    let expected = recorded_delete_literals(records);
    let summary = rebuild_proofids_summary_after_disposal(&mut sink, &snapshot);
    assert_eq!(
        summary.len, record_count,
        "every record rebuilt, Deletes included"
    );
    assert_eq!(
        summary.delete_deltas, expected,
        "the replayed deletions deleted other literals than the original's Delete records"
    );
    assert!(
        expected.iter().sum::<usize>() > 0,
        "the original deleted no clause literals ({} Delete records)",
        expected.len()
    );
}

#[test]
fn rebuild_owned_delete_records_after_reduction_past_reduce_init() {
    let (boxes, holes) = (8usize, 7usize);
    let mut script = String::from("(set-logic QF_UF)");
    for i in 0..boxes {
        for j in 0..holes {
            script.push_str(&format!("(declare-const x{i}y{j} Bool)"));
        }
    }
    for i in 0..boxes {
        script.push_str("(assert (or");
        for j in 0..holes {
            script.push_str(&format!(" x{i}y{j}"));
        }
        script.push_str("))");
    }
    for j in 0..holes {
        for a in 0..boxes {
            for b in (a + 1)..boxes {
                script.push_str(&format!("(assert (or (not x{a}y{j}) (not x{b}y{j})))"));
            }
        }
    }
    script.push_str("(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = FullRetainedCertificate::with_level(&snapshot, UnsatEvidenceLevel::Full);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    let start = Instant::now();
    let mut stats = EngineStats::default();
    let (answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut Instant::now(),
    );
    let deletes = sink
        .structural_capture
        .introductions()
        .iter()
        .filter(|record| matches!(record, IntroductionRecipe::Delete { .. }))
        .count();
    let deleted_clauses: usize = sink
        .structural_capture
        .introductions()
        .iter()
        .filter_map(|record| match record {
            IntroductionRecipe::Delete { clauses, .. } => Some(clauses.len()),
            _ => None,
        })
        .sum();
    eprintln!(
        "c2xdel reduction wall={:?} conflicts={} learned={} reductions={} records={} deletes={} deleted_clauses={}",
        start.elapsed(),
        stats.sat.conflicts,
        stats.sat.learned_clauses,
        stats.sat.reductions,
        sink.structural_capture.introductions().len(),
        deletes,
        deleted_clauses,
    );
    assert!(
        stats.sat.conflicts > 1_000,
        "search passed REDUCE_INIT (conflicts={})",
        stats.sat.conflicts
    );
    assert!(
        stats.sat.reductions >= 1,
        "the reducer ran (reductions={})",
        stats.sat.reductions
    );
    // The reducer's learned-clause deletions have no captured recipes, so the capture aborts
    // at the final conflict and the answer is a certificate failure, not Unsat.
    assert!(
        matches!(answer, EngineAnswer::CertificateFailure(_)),
        "{:?}",
        sink.failure
    );
    assert_eq!(
        sink.structural_capture.failure(),
        Some(crate::engine::retained::ReplayIncompatibility::MissingRecipe)
    );
    let records = sink.structural_capture.introductions();
    let record_count = records.len();
    assert!(
        records
            .iter()
            .any(|record| matches!(record, IntroductionRecipe::Delete { .. })),
        "reduction search produced no Delete record"
    );
    assert_delete_records_consistent(records);
    // D: a record after the first Delete rebuilds and is accepted on the fresh checker. The
    // Full-evidence flow has no TrustedLearned or Final record after the first Delete
    // (the checker refuses TrustedLearned at Full evidence with
    // `CertificateError::TrustedLearnedClauseAtFull`; the capture aborts at the final
    // conflict, so no Final record is captured); the records that follow are Root.
    let first_delete = records
        .iter()
        .position(|record| matches!(record, IntroductionRecipe::Delete { .. }))
        .unwrap();
    assert!(
        records[first_delete + 1..]
            .iter()
            .any(|record| matches!(record, IntroductionRecipe::Root { .. })),
        "no Root record follows the first Delete"
    );
    // The original certificate applied these deletions when it accepted each Delete
    // record; replaying the records must make the fresh checker delete exactly the
    // same literals, per record.
    let expected = recorded_delete_literals(records);
    let summary = rebuild_proofids_summary_after_disposal(&mut sink, &snapshot);
    assert_eq!(
        summary.len, record_count,
        "every record rebuilt, Deletes included"
    );
    assert_eq!(
        summary.delete_deltas, expected,
        "the replayed deletions deleted other literals than the original's Delete records"
    );
    assert!(
        expected.iter().sum::<usize>() > 0,
        "the original deleted no clause literals ({} Delete records)",
        expected.len()
    );
}

#[test]
fn rebuild_owned_delete_records_replay_bundled_deletions() {
    // `a` is false at the root; each `(or a ..)` clause is simplified and its original
    // clause joins the deletion queue at the next flush. The tautology assert is deleted
    // without a flush, so the following assert's flush bundles two deletions into one
    // `DeleteClauses`.
    let script = "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(declare-const d Bool)(declare-const e Bool)(declare-const f Bool)(declare-const g Bool)(declare-const h Bool)(declare-const i Bool)(assert (not a))(assert (or a b c))(assert (or a d e))(assert (or a f g))(assert (or f (not f)))(assert (or a h i))(assert (not b))(assert (not c))(assert (not d))(assert (not e))(assert (not h))(assert (not i))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = FullRetainedCertificate::with_level(&snapshot, UnsatEvidenceLevel::Full);
    let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    let mut stats = EngineStats::default();
    let (answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut stats,
        encoder,
        &mut Instant::now(),
    );
    assert!(
        matches!(&answer, EngineAnswer::Incomplete),
        "answer: sat={} unsat={} rejected={} stopped={} cert={} incomp={}",
        matches!(&answer, EngineAnswer::Sat(_)),
        matches!(&answer, EngineAnswer::Unsat(_)),
        matches!(&answer, EngineAnswer::Rejected(_)),
        matches!(&answer, EngineAnswer::Stopped(_)),
        matches!(&answer, EngineAnswer::CertificateFailure(_)),
        matches!(&answer, EngineAnswer::Incomplete),
    );
    assert_eq!(
        sink.structural_capture.failure(),
        Some(crate::engine::retained::ReplayIncompatibility::MissingRecipe)
    );
    let records = sink.structural_capture.introductions();
    let record_count = records.len();
    assert!(
        records.iter().any(|record| {
            matches!(record, IntroductionRecipe::Delete { clauses } if clauses.len() >= 2)
        }),
        "no Delete record bundled two or more clauses"
    );
    assert_delete_records_consistent(records);
    // A replayed multi-clause deletion must drop every one of the record's literals:
    // the per-record comparison catches a dropped clause among several.
    let expected = recorded_delete_literals(records);
    let summary = rebuild_proofids_summary_after_disposal(&mut sink, &snapshot);
    assert_eq!(
        summary.len, record_count,
        "every record rebuilt, Deletes included"
    );
    assert_eq!(
        summary.delete_deltas, expected,
        "the replayed deletions deleted other literals than the original's Delete records"
    );
    assert!(
        expected.iter().sum::<usize>() > 0,
        "the original deleted no clause literals ({} Delete records)",
        expected.len()
    );
}

/// The number of clauses a record emitted.
fn emitted_clause_count(record: &IntroductionRecipe) -> u32 {
    match record {
        IntroductionRecipe::Root { clauses, .. }
        | IntroductionRecipe::Definition { clauses, .. }
        | IntroductionRecipe::DefaultEncoding { clauses, .. }
        | IntroductionRecipe::TermIte { clauses, .. }
        | IntroductionRecipe::Proxy { clauses, .. } => clauses.len() as u32,
        IntroductionRecipe::ImpliedEquality { .. } => 1,
        _ => 0,
    }
}

#[test]
fn retained_capture_delete_records_name_the_deleted_clauses() {
    let mut saw_later_ordinal = false;
    for body in [
        "(assert b)(assert (and (or a b) (or a c)))",
        "(assert a)(assert (= c (and a b)))",
        "(assert a)(assert (or c (xor a b)))",
    ] {
        let script = format!(
            "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(declare-const s Bool){body}(assert s)(assert (not s))(check-sat)"
        );
        let (_session, snapshot, control) = prepared_script(&script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let certificate = FullRetainedCertificate::with_level(&snapshot, UnsatEvidenceLevel::Full);
        let encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
            .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
        let (_answer, sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        let capture = &sink.structural_capture;
        let records = capture.introductions();
        assert_delete_records_consistent(records);
        let mut named = FxHashSet::default();
        for record in records {
            let IntroductionRecipe::Delete { clauses, .. } = record else {
                continue;
            };
            for &(emitter, ordinal) in clauses.iter() {
                saw_later_ordinal |= ordinal > 0;
                let step = capture
                    .step_of_record(emitter)
                    .expect("the emitting record was accepted as a step");
                assert!(
                    named.insert(AcceptedClauseId::new(step, ordinal)),
                    "clause ({emitter}, {ordinal}) is named by two Delete records"
                );
            }
        }
        assert!(!named.is_empty(), "the check deleted a captured clause");
        // The certificate keeps its own ledger of live accepted clauses by handle: a captured
        // clause is missing from it exactly when the certificate deleted it.
        let mut deleted = FxHashSet::default();
        for (index, record) in records.iter().enumerate() {
            let Some(step) = capture.step_of_record(index) else {
                continue;
            };
            for ordinal in 0..emitted_clause_count(record) {
                let handle = AcceptedClauseId::new(step, ordinal);
                if !sink.accepted_clause_keys.contains_key(&handle) {
                    deleted.insert(handle);
                }
            }
        }
        assert_eq!(
            named, deleted,
            "Delete records and the certificate's ledger disagree on the deleted clauses"
        );
    }
    assert!(
        saw_later_ordinal,
        "no deleted clause follows its record's first clause"
    );
}
