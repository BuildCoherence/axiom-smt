fn rejects_current_tail(
    seed: impl FnOnce(&mut StructuralCapture),
    damage: impl FnOnce(&mut PlanInputs),
) {
    with_owner(|owner, snapshot, control, _| {
        seed(&mut owner.solver.certificate.structural_capture);
        let (view, consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let graph = &owner.solver.certificate.structural_capture;
        let mut key = PlanInputs::capture(graph, &view, &consumers, registry);
        assert!(key.same_current(graph, &view, &consumers, registry));
        damage(&mut key);
        assert!(!key.same_current(graph, &view, &consumers, registry));
    });
}

#[test]
fn current_introduction_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            assert!(key.introductions.len() > 1);
            key.introductions.pop();
        },
    );
}

#[test]
fn current_clause_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            assert!(key.clauses.len() > 1);
            key.clauses.pop();
        },
    );
}

#[test]
fn current_link_tail_is_compared() {
    rejects_current_tail(
        |graph| {
            seed_capture_link(graph);
            seed_capture_link(graph);
        },
        |key| {
            key.links.pop();
        },
    );
}

#[test]
fn current_normalization_tail_is_compared() {
    rejects_current_tail(
        |graph| {
            seed_capture_normalization(graph);
            seed_capture_normalization(graph);
        },
        |key| {
            key.normalizations.pop();
        },
    );
}

#[test]
fn current_metadata_contents_are_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            let record = *key.metadata.keys().next().unwrap();
            let meta = key.metadata.remove(&record).unwrap();
            key.metadata.insert(usize::MAX, meta);
        },
    );
}

#[test]
fn current_consumer_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            assert!(key.consumers.len() > 1);
            key.consumers.last_mut().unwrap().administrative ^= true;
        },
    );
}

#[test]
fn current_raw_body_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            key.consumers
                .iter_mut()
                .find(|row| !row.raw.is_empty())
                .unwrap()
                .raw
                .push(Lit(0));
        },
    );
}

#[test]
fn current_semantic_body_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            key.consumers
                .iter_mut()
                .find(|row| !row.semantic.is_empty())
                .unwrap()
                .semantic
                .push(Lit(0));
        },
    );
}

#[test]
fn current_position_tail_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            key.consumers
                .iter_mut()
                .find(|row| !row.positions.is_empty())
                .unwrap()
                .positions
                .push(None);
        },
    );
}

#[test]
fn current_ancestry_first_member_is_compared() {
    rejects_current_tail(
        |_| {},
        |key| {
            let row = key
                .consumers
                .iter_mut()
                .find(|row| row.ancestry.ids().next().is_some())
                .unwrap();
            let mut ancestry: Vec<_> = row.ancestry.ids().collect();
            assert_ne!(ancestry[0], ArtifactId::LOCAL);
            ancestry[0] = ArtifactId::LOCAL;
            row.ancestry.replace_ids_for_test(ancestry);
        },
    );
}

#[test]
fn reused_plan_checks_the_last_named_artifact() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        assert!(!memo.entry.as_ref().unwrap().named.is_empty());
        memo.entry
            .as_mut()
            .unwrap()
            .named
            .push(ArtifactId::from_raw(u32::MAX - 1));
        let (view, consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let _path = SealPathGuard::enter(SealPath::Full);
        assert!(memo
            .selection(
                &owner.solver.certificate.structural_capture,
                snapshot,
                control,
                &view,
                &consumers,
                registry
            )
            .is_err());
        assert!(memo.entry.is_none());
    });
}

#[test]
fn reused_plan_checks_metadata_after_the_first_record() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let record = *memo
            .entry
            .as_ref()
            .unwrap()
            .plan
            .records
            .iter()
            .skip(1)
            .rev()
            .find(|record| {
                owner
                    .solver
                    .certificate
                    .structural_capture
                    .metadata()
                    .contains_key(record)
            })
            .unwrap();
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
        memo.entry.as_mut().unwrap().inputs =
            PlanInputs::capture(graph, &view, &consumers, registry);
        let _path = SealPathGuard::enter(SealPath::Full);
        assert!(memo
            .selection(graph, snapshot, control, &view, &consumers, registry)
            .is_err());
        assert!(memo.entry.is_none());
    });
}

#[test]
fn consecutive_successful_seals_keep_one_reusable_selection() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let before = observations_for_test();
        for _ in 0..3 {
            CurrentReplayReady::seal_with_plan(
                owner,
                snapshot,
                control,
                activation,
                &[],
                &mut memo,
            )
            .unwrap();
            assert!(memo.entry.is_some());
        }
        let after = observations_for_test();
        assert_eq!(after.reused - before.reused, 3);
        assert_eq!(after.computed - before.computed, 0);
        assert_eq!(after.compared - before.compared, 3);
        assert_eq!(after.mismatches, before.mismatches);
    });
}

#[test]
fn selection_reuse_observes_fewer_poll_deadlines_than_recomputation() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    with_owner(|owner, snapshot, control, _| {
        let (view, consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let graph = &owner.solver.certificate.structural_capture;
        let polls = Rc::new(Cell::new(0usize));
        let arm = Rc::new(Cell::new(false));
        let cutoff = Rc::new(Cell::new(usize::MAX));
        let clock_polls = polls.clone();
        let clock_arm = arm.clone();
        let clock_cutoff = cutoff.clone();
        let timed = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                cancellation: None,
            },
            move || {
                let next = clock_polls.get() + 1;
                clock_polls.set(next);
                if clock_arm.get() && next >= clock_cutoff.get() {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let _path = SealPathGuard::enter(SealPath::Full);
        let mut memo = PlanMemo::new(snapshot, &timed);
        let candidate = memo
            .selection(graph, snapshot, &timed, &view, &consumers, registry)
            .unwrap();
        let full_plan = candidate.plan.clone();
        memo.publish(candidate);
        polls.set(0);
        let candidate = memo
            .selection(graph, snapshot, &timed, &view, &consumers, registry)
            .unwrap();
        assert_eq!(candidate.plan, full_plan);
        let reused_polls = polls.get();
        memo.publish(candidate);
        memo.clear();
        polls.set(0);
        let candidate = memo
            .selection(graph, snapshot, &timed, &view, &consumers, registry)
            .unwrap();
        assert_eq!(candidate.plan, full_plan);
        let computed_polls = polls.get();
        assert!(computed_polls > reused_polls);
        memo.publish(candidate);
        cutoff.set(reused_polls + 1);
        arm.set(true);
        polls.set(0);
        let candidate = memo
            .selection(graph, snapshot, &timed, &view, &consumers, registry)
            .unwrap();
        assert_eq!(candidate.plan, full_plan);
        assert_eq!(polls.get(), reused_polls);
        memo.publish(candidate);
        memo.clear();
        polls.set(0);
        assert!(matches!(
            memo.selection(graph, snapshot, &timed, &view, &consumers, registry),
            Err(RepeatFailure::Execution(Failure::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    crate::check_control::StopReason::TimedOut
                ))
            )))
        ));
        assert!(memo.entry.is_none());
        println!(
            "poll_deadlines reused={reused_polls} computed={computed_polls} cutoff={}",
            cutoff.get()
        );
    });
}
