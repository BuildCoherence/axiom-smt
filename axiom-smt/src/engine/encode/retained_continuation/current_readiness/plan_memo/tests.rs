use super::*;
use crate::engine::encode::tests::prepared_script;
use crate::engine::sat::certificate::NoLrat;
use crate::query::CheckLimits;
const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";
fn with_owner(inspect: impl FnOnce(&mut Owner<'_, NoLrat>, &QuerySnapshot, &CheckControl, &[Lit])) {
    let (_, snapshot, control) = prepared_script(SCRIPT);
    with_bound_owner(&snapshot, &control, inspect);
}
fn with_bound_owner(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    inspect: impl FnOnce(&mut Owner<'_, NoLrat>, &QuerySnapshot, &CheckControl, &[Lit]),
) {
    let dag = Dag::build(snapshot, control).unwrap();
    let mut sink = Sink::<NoLrat>::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), sink);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, &dag, solver)
        .unwrap_or_else(|sink| panic!("{:?}", sink.failure));
    encoder.encode(control).unwrap();
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    let true_lit = encoder.true_lit;
    let owner =
        crate::engine::retained::RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let mut sink = Sink::<NoLrat>::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    let retired = continue_checked(owner, sink, snapshot, control)
        .unwrap_or_else(|_| panic!("checked continuation refused"));
    let mut completed =
        complete_repeat(retired, snapshot, control, &mut EngineStats::default()).unwrap();
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let activation = completed.retired.activation().to_vec();
    let _path = SealPathGuard::enter(SealPath::Inductive);
    inspect(
        completed.retired.owner_mut(),
        snapshot,
        control,
        &activation,
    );
}
fn filled_memo<'a>(
    owner: &mut Owner<'_, NoLrat>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    activation: &[Lit],
) -> PlanMemo<'a> {
    let mut memo = PlanMemo::new(snapshot, control);
    CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
        .unwrap();
    assert!(memo.entry.is_some());
    memo
}
fn recomputes(damage: impl FnOnce(&mut PlanInputs)) {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        damage(&mut memo.entry.as_mut().unwrap().inputs);
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        let after = observations_for_test();
        assert_eq!(after.computed - before.computed, 1);
        assert_eq!(after.reused - before.reused, 0);
        assert_eq!(after.compared - before.compared, 1);
        assert_eq!(after.mismatches, before.mismatches);
    });
}
macro_rules! input_change {
    ($name:ident,$damage:expr) => {
        #[test]
        fn $name() {
            recomputes($damage);
        }
    };
}
input_change!(introductions_changed, |key: &mut PlanInputs| {
    assert!(key.introductions.pop().is_some());
});
input_change!(metadata_changed, |key: &mut PlanInputs| {
    assert!(!key.metadata.is_empty());
    key.metadata.clear();
});
input_change!(binding_changed, |key: &mut PlanInputs| {
    assert!(key.binding.take().is_some());
});
input_change!(local_context_changed, |key: &mut PlanInputs| {
    assert!(key.local_context.take().is_some());
});
input_change!(clauses_changed, |key: &mut PlanInputs| {
    assert!(key.clauses.pop().is_some());
});
input_change!(links_changed, |key: &mut PlanInputs| {
    key.links.push(CapturedTransientLink {
        artifact: ArtifactId::LOCAL,
        handle: crate::certify::AcceptedStepId::new(0, crate::certify::StepId::new(0)),
        record: 0,
        target: TransientLinkTarget::RootUnit(Lit(0)),
    });
});
input_change!(normalizations_changed, |key: &mut PlanInputs| {
    key.normalizations.push(RootNormalization {
        source_artifact: ArtifactId::LOCAL,
        source: vec![].into(),
        output: vec![].into(),
        outcome: RootNormalizationOutcome::Tautology,
        reasons: vec![].into(),
    });
});
input_change!(selector_check_changed, |key: &mut PlanInputs| {
    let mut view = (*key.view).clone();
    view.corrupt_current_readiness_for_test(false);
    key.view = Arc::new(view);
});
input_change!(selector_limit_changed, |key: &mut PlanInputs| {
    let mut view = (*key.view).clone();
    view.corrupt_current_readiness_for_test(true);
    key.view = Arc::new(view);
});
input_change!(consumer_source_changed, |key: &mut PlanInputs| {
    key.consumers[0].source = CheckedOccurrenceSource::Unit {
        slot: usize::MAX,
        role: u8::MAX,
    };
});
input_change!(consumer_administrative_changed, |key: &mut PlanInputs| {
    key.consumers[0].administrative ^= true;
});
input_change!(consumer_artifact_changed, |key: &mut PlanInputs| {
    let c = key
        .consumers
        .iter_mut()
        .find(|c| c.artifact != ArtifactId::LOCAL)
        .unwrap();
    c.artifact = ArtifactId::LOCAL;
});
input_change!(consumer_raw_changed, |key: &mut PlanInputs| {
    key.consumers[0].raw.push(Lit(0));
});
input_change!(consumer_semantic_changed, |key: &mut PlanInputs| {
    key.consumers[0].semantic.push(Lit(0));
});
input_change!(consumer_positions_changed, |key: &mut PlanInputs| {
    key.consumers[0].positions.push(None);
});
input_change!(consumer_ancestry_changed, |key: &mut PlanInputs| {
    let mut ids: Vec<_> = key.consumers[0].ancestry.ids().collect();
    ids.push(ArtifactId::LOCAL);
    key.consumers[0].ancestry.replace_ids_for_test(ids);
});
input_change!(registry_revision_changed, |key: &mut PlanInputs| {
    key.registry.as_mut().unwrap().damage_revision_for_test();
});
input_change!(registry_identity_changed, |key: &mut PlanInputs| {
    key.registry.as_mut().unwrap().damage_identity_for_test();
});
input_change!(registry_container_changed, |key: &mut PlanInputs| {
    key.registry.as_mut().unwrap().damage_container_for_test();
});
input_change!(registry_unhealthy, |key: &mut PlanInputs| {
    key.registry = None;
});
#[test]
fn unchanged_inputs_reuse_and_new_request_starts_empty() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        let after = observations_for_test();
        assert_eq!(after.reused - before.reused, 1);
        assert_eq!(after.computed - before.computed, 0);
        assert_eq!(after.compared - before.compared, 1);
        drop(memo);
        let mut next = PlanMemo::new(snapshot, control);
        assert!(next.entry.is_none());
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut next)
            .unwrap();
        assert_eq!(observations_for_test().computed - after.computed, 1);
    });
}
#[test]
#[should_panic(expected = "reused replay selection disagrees with recomputation")]
fn plan_reference_rejects_a_corrupted_reused_selection() {
    with_owner(|owner, snapshot, control, activation| {
        let _reference = crate::engine::recompute_switch::set_off_for_test(false);
        let mut memo = filled_memo(owner, snapshot, control, activation);
        memo.entry
            .as_mut()
            .unwrap()
            .plan
            .corrupt_selection_for_test();
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
    });
}

#[test]
fn different_snapshot_borrow_recomputes_without_publishing() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let other = snapshot.clone();
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, &other, control, activation, &[], &mut memo)
            .unwrap();
        assert_eq!(observations_for_test().computed - before.computed, 1);
        assert!(memo.entry.is_none());
    });
}
#[test]
fn different_control_borrow_recomputes_without_publishing() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let other = CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: None,
        });
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, &other, activation, &[], &mut memo)
            .unwrap();
        assert_eq!(observations_for_test().computed - before.computed, 1);
        assert!(memo.entry.is_none());
    });
}
#[test]
fn stopped_seal_discards_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let _ = control.exhaust(crate::check_control::ResourceKind::Memory);
        assert!(CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo
        )
        .is_err());
        assert!(memo.entry.is_none());
    });
}
#[test]
fn capture_refusal_discards_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let (_, other, _) = prepared_script(SCRIPT);
        owner
            .solver
            .certificate
            .structural_capture
            .set_capture_binding_for_test(
                crate::certify::CheckBinding::for_snapshot(&other).unwrap(),
            );
        assert!(CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo
        )
        .is_err());
        assert!(memo.entry.is_none());
    });
}
#[test]
fn global_guard_refusal_discards_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let wrong = [!owner.true_lit];
        assert!(CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            &wrong,
            &[],
            &mut memo
        )
        .is_err());
        assert!(memo.entry.is_none());
    });
}
#[test]
fn consume_epoch_refusal_discards_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let mut ready = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        )
        .unwrap();
        ready.epoch = ready.epoch.wrapping_add(1);
        assert!(ready
            .consume(owner, snapshot, control, activation, &[], &mut memo)
            .is_err());
        assert!(memo.entry.is_none());
    });
}

#[test]
fn reused_plan_rechecks_named_artifact_readability() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        memo.entry
            .as_mut()
            .unwrap()
            .named
            .push(ArtifactId::from_raw(u32::MAX - 1));
        assert!(CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo
        )
        .is_err());
        assert!(memo.entry.is_none());
    });
}

#[test]
fn reused_plan_rechecks_needed_metadata() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let record = *memo
            .entry
            .as_ref()
            .unwrap()
            .plan
            .records
            .iter()
            .find(|r| {
                owner
                    .solver
                    .certificate
                    .structural_capture
                    .metadata()
                    .contains_key(r)
            })
            .expect("needed metadata");
        owner
            .solver
            .certificate
            .structural_capture
            .damage_metadata_provenance_for_test(record, u64::MAX);
        let (view, consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let graph = &owner.solver.certificate.structural_capture;
        assert!(graph.metadata()[&record].validate_for(snapshot).is_err());
        memo.entry.as_mut().unwrap().inputs =
            PlanInputs::capture(graph, &view, &consumers, registry);
        let _path = SealPathGuard::enter(SealPath::Full);
        assert!(memo
            .selection(graph, snapshot, control, &view, &consumers, registry)
            .is_err());
        assert!(memo.entry.is_none());
    });
}
use crate::engine::encode::structural_capture::CaptureStorage;

fn captured_inputs(
    owner: &Owner<'_, NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> PlanInputs {
    let (view, consumers, registry) = owner
        .solver
        .current_occurrence_records(snapshot, control)
        .unwrap();
    PlanInputs::capture(
        &owner.solver.certificate.structural_capture,
        &view,
        &consumers,
        registry,
    )
}

fn capture_change(
    seed: impl FnOnce(&mut StructuralCapture),
    damage: impl FnOnce(&mut StructuralCapture),
) {
    with_owner(|owner, snapshot, control, _| {
        seed(&mut owner.solver.certificate.structural_capture);
        let before = captured_inputs(owner, snapshot, control);
        damage(&mut owner.solver.certificate.structural_capture);
        let after = captured_inputs(owner, snapshot, control);
        assert!(!before.same_inputs(&after));
    });
}

macro_rules! graph_capture_change {
    ($name:ident, $damage:expr) => {
        #[test]
        fn $name() {
            capture_change(|_| {}, $damage);
        }
    };
}

graph_capture_change!(
    capture_introductions_changed,
    |graph: &mut StructuralCapture| {
        assert!(!graph.introductions().is_empty());
        graph.truncate_introductions_for_test(0);
    }
);
graph_capture_change!(capture_metadata_changed, |graph: &mut StructuralCapture| {
    let record = *graph.metadata().keys().next().unwrap();
    graph.damage_metadata_provenance_for_test(record, u64::MAX);
});
graph_capture_change!(capture_binding_changed, |graph: &mut StructuralCapture| {
    let (_, other, _) = prepared_script(SCRIPT);
    graph.set_capture_binding_for_test(crate::certify::CheckBinding::for_snapshot(&other).unwrap());
});
graph_capture_change!(
    capture_local_context_changed,
    |graph: &mut StructuralCapture| {
        assert!(graph.local_context().is_some());
        graph.omit_local_context();
    }
);
graph_capture_change!(
    capture_clause_record_changed,
    |graph: &mut StructuralCapture| {
        graph.clauses_mut_for_test()[0].record = usize::MAX;
    }
);
graph_capture_change!(
    capture_clause_ordinal_changed,
    |graph: &mut StructuralCapture| {
        graph.clauses_mut_for_test()[0].ordinal = u32::MAX;
    }
);
graph_capture_change!(
    capture_clause_source_changed,
    |graph: &mut StructuralCapture| {
        let row = &mut graph.clauses_mut_for_test()[0];
        row.source = if row.source == ClauseSource::Encoding {
            ClauseSource::OriginalAssertion
        } else {
            ClauseSource::Encoding
        };
    }
);
graph_capture_change!(
    capture_clause_artifact_changed,
    |graph: &mut StructuralCapture| {
        graph.clauses_mut_for_test()[0].artifact = ArtifactId::from_raw(u32::MAX - 1);
    }
);

fn seed_capture_link(graph: &mut StructuralCapture) {
    graph.push_link_for_test(CapturedTransientLink {
        artifact: ArtifactId::LOCAL,
        handle: crate::certify::AcceptedStepId::new(0, crate::certify::StepId::new(0)),
        record: 0,
        target: TransientLinkTarget::RootUnit(Lit(0)),
    });
}

macro_rules! link_capture_change {
    ($name:ident, $damage:expr) => {
        #[test]
        fn $name() {
            capture_change(seed_capture_link, $damage);
        }
    };
}

link_capture_change!(
    capture_link_artifact_changed,
    |graph: &mut StructuralCapture| {
        graph.links_mut_for_test().last_mut().unwrap().artifact =
            ArtifactId::from_raw(u32::MAX - 1);
    }
);
link_capture_change!(
    capture_link_handle_changed,
    |graph: &mut StructuralCapture| {
        graph.links_mut_for_test().last_mut().unwrap().handle =
            crate::certify::AcceptedStepId::new(1, crate::certify::StepId::new(0));
    }
);
link_capture_change!(
    capture_link_record_changed,
    |graph: &mut StructuralCapture| {
        graph.links_mut_for_test().last_mut().unwrap().record = usize::MAX;
    }
);
link_capture_change!(
    capture_link_kind_changed,
    |graph: &mut StructuralCapture| {
        graph.links_mut_for_test().last_mut().unwrap().target =
            TransientLinkTarget::Clause(vec![Lit(0)].into_boxed_slice());
    }
);
link_capture_change!(
    capture_link_root_literal_changed,
    |graph: &mut StructuralCapture| {
        graph.links_mut_for_test().last_mut().unwrap().target =
            TransientLinkTarget::RootUnit(Lit(1));
    }
);
#[test]
fn capture_link_clause_body_changed() {
    capture_change(
        |graph| {
            seed_capture_link(graph);
            graph.links_mut_for_test().last_mut().unwrap().target =
                TransientLinkTarget::Clause(vec![Lit(0)].into_boxed_slice());
        },
        |graph| {
            graph.links_mut_for_test().last_mut().unwrap().target =
                TransientLinkTarget::Clause(vec![Lit(1)].into_boxed_slice());
        },
    );
}

fn seed_capture_normalization(graph: &mut StructuralCapture) {
    graph.record_normalization(RootNormalization {
        source_artifact: ArtifactId::LOCAL,
        source: vec![Lit(0)].into_boxed_slice(),
        output: vec![Lit(0)].into_boxed_slice(),
        outcome: RootNormalizationOutcome::Tautology,
        reasons: Vec::new().into_boxed_slice(),
    });
}

macro_rules! normalization_capture_change {
    ($name:ident, $damage:expr) => {
        #[test]
        fn $name() {
            capture_change(seed_capture_normalization, $damage);
        }
    };
}

normalization_capture_change!(
    capture_normalization_artifact_changed,
    |graph: &mut StructuralCapture| {
        graph
            .normalizations_mut_for_test()
            .last_mut()
            .unwrap()
            .source_artifact = ArtifactId::from_raw(u32::MAX - 1);
    }
);
normalization_capture_change!(
    capture_normalization_source_changed,
    |graph: &mut StructuralCapture| {
        graph
            .normalizations_mut_for_test()
            .last_mut()
            .unwrap()
            .source = vec![Lit(1)].into_boxed_slice();
    }
);
normalization_capture_change!(
    capture_normalization_output_changed,
    |graph: &mut StructuralCapture| {
        graph
            .normalizations_mut_for_test()
            .last_mut()
            .unwrap()
            .output = vec![Lit(1)].into_boxed_slice();
    }
);
normalization_capture_change!(
    capture_normalization_outcome_changed,
    |graph: &mut StructuralCapture| {
        graph
            .normalizations_mut_for_test()
            .last_mut()
            .unwrap()
            .outcome = RootNormalizationOutcome::Satisfied(Lit(0));
    }
);
normalization_capture_change!(
    capture_normalization_reasons_changed,
    |graph: &mut StructuralCapture| {
        graph
            .normalizations_mut_for_test()
            .last_mut()
            .unwrap()
            .reasons = vec![(Lit(0), ArtifactId::LOCAL)].into_boxed_slice();
    }
);

#[test]
fn consume_audit_refusal_discards_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let mut ready = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        )
        .unwrap();
        assert!(ready.originals.pop().is_some());
        assert!(ready
            .consume(owner, snapshot, control, activation, &[], &mut memo)
            .is_err());
        assert!(memo.entry.is_none());
    });
}

input_change!(consumer_count_changed, |key: &mut PlanInputs| {
    assert!(key.consumers.pop().is_some());
});

include!("tail_comparison_tests.rs");
include!("recompute_switch_tests.rs");

#[test]
fn plan_ancestry_key_does_not_materialize_growing_context() {
    use crate::engine::artifact::{count_node_visits_for_test, growing_context};
    with_owner(|owner, snapshot, control, _| {
        let (view, mut consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let graph = &owner.solver.certificate.structural_capture;
        for assertions in [1, 8, 64, 512] {
            consumers[0]
                .1
                .replace_ancestry_for_test(growing_context(assertions));
            let materialized = count_node_visits_for_test(|| {
                let key = PlanInputs::capture(graph, &view, &consumers, registry);
                for _ in 0..32 {
                    assert!(key.same_current(graph, &view, &consumers, registry));
                }
            });
            assert_eq!(materialized, 0, "assertions={assertions}");
        }
    });
}

include!("revision_tests.rs");

include!("fusion_tests.rs");

include!("memo_index_tests.rs");
