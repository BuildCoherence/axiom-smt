use super::super::tests::{checked_retained_producer, prepared_script};
use super::*;
use crate::engine::dag::Dag;

#[test]
fn retained_map_real_producer_rejects_stale_limit_and_foreign_transaction() {
    use crate::engine::sat::certificate::AttachmentSink;
    for foreign in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let original = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .view
            .clone();
        let rejected = if foreign {
            let mut other = checked_retained_producer(&snapshot, &control, &dag);
            other.encode(&control).unwrap();
            other
                .solver
                .certificate
                .current_map
                .as_ref()
                .unwrap()
                .view
                .clone()
        } else {
            let variable = encoder.solver.new_var();
            encoder.solver.freeze_var(variable);
            let grown = encoder
                .solver
                .checked_selector_view(&snapshot, original.transaction())
                .unwrap();
            encoder
                .solver
                .certificate
                .refresh_retained_map(grown)
                .unwrap();
            original
        };
        let before = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .view
            .clone();
        assert!(encoder
            .solver
            .certificate
            .refresh_retained_map(rejected)
            .is_err());
        let sink = &encoder.solver.certificate;
        assert!(sink.current_map.as_ref().unwrap().view.same_check(&before));
        assert_eq!(
            sink.current_map.as_ref().unwrap().view.limit(),
            before.limit()
        );
        assert!(!sink.ready_for_search());
    }
}

#[test]
fn retained_map_real_producer_rejects_each_side_of_corrupt_inverse() {
    use crate::certify::TransientCertificateSink;
    for forward in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        let variable = encoder.true_lit.var();
        let map = encoder.solver.certificate.current_map.as_mut().unwrap();
        assert_eq!(map.variables[&variable], 0);
        assert_ne!(map.physical[1], variable);
        if forward {
            *map.variables.get_mut(&variable).unwrap() = 1;
        } else {
            map.physical.swap(0, 1);
        }
        assert_eq!(
            map.project(variable.pos().into()),
            Err(CertificateError::InvalidDefinition)
        );
        assert!(encoder
            .solver
            .certificate
            .project_literal(variable.pos().into())
            .is_err());
        assert!(!encoder.solver.certificate.ready_for_search());
    }
}

#[test]
fn retained_map_equal_view_many_introductions_preserves_exact_inverse() {
    let mut script = String::from("(set-logic QF_UF)");
    for i in 0..256 {
        script.push_str(&format!("(declare-const p{i} Bool)"));
    }
    script.push_str("(assert (or");
    for i in 0..256 {
        script.push_str(&format!(" p{i}"));
    }
    script.push_str("))(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let transaction = encoder
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .transaction()
        .clone();
    let view = encoder
        .solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    let count = encoder.solver.num_vars() - 17;
    let map = encoder.solver.certificate.current_map.as_mut().unwrap();
    assert!(map.view.same_check(&view));
    assert!(count > 256);
    assert_eq!(map.refresh(view), Ok(()));
    assert_eq!(map.physical.len(), count as usize);
    assert_eq!(map.variables.len(), map.physical.len());
    for (index, &variable) in map.physical.iter().enumerate() {
        assert_eq!(map.variables.get(&variable), Some(&(index as u32)));
    }
    for (&variable, &index) in &map.variables {
        assert_eq!(map.physical.get(index as usize), Some(&variable));
    }
    for index in 0..count {
        let variable = Var(17 + index);
        assert_eq!(map.accepted_variable(variable, map.stream()), Ok(index));
        for positive in [false, true] {
            assert_eq!(
                map.project(SatLiteral {
                    variable: variable.0,
                    positive
                }),
                Ok(Some(SatLiteral {
                    variable: index,
                    positive
                }))
            );
        }
    }
    assert_eq!(map.variables.len(), count as usize);
    assert_eq!(map.physical.len(), count as usize);
    assert!(encoder.solver.certificate.ready_for_search());
}

#[test]
fn retained_map_changed_selector_classification_rejects_without_installing() {
    use crate::certify::TransientCertificateFailure;
    use crate::engine::sat::certificate::AttachmentSink;
    for active in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        assert!(encoder.solver.certificate.ready_for_search());
        let old = encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .view
            .clone();
        let variable = encoder.true_lit.var();
        assert!(!old.is_selector(variable));
        encoder
            .solver
            .corrupt_retained_selector_role_for_test(variable, active);
        let view = encoder
            .solver
            .checked_selector_view(&snapshot, old.transaction())
            .unwrap();
        assert!(view.same_transaction(&old));
        assert!(view.is_selector(variable));
        assert_eq!(view.active_guard(variable.neg()), active);
        let emitted = encoder.solver.certificate.checker.emitted_step_count();
        let pending = encoder.solver.certificate.pending.len();
        let raw_pending = encoder.solver.certificate.raw_pending.clone();
        assert!(
            matches!(encoder.solver.certificate.refresh_retained_map(view),
            Err(crate::engine::sat::certificate::ConsumptionError::Certificate(error))
                if error == TransientCertificateFailure::rejected(CertificateError::InvalidDefinition))
        );
        let certificate = &encoder.solver.certificate;
        assert!(certificate
            .current_map
            .as_ref()
            .unwrap()
            .view
            .same_check(&old));
        assert_eq!(certificate.checker.emitted_step_count(), emitted);
        assert_eq!(certificate.pending.len(), pending);
        assert_eq!(certificate.raw_pending, raw_pending);
        assert!(!certificate.ready_for_search());
    }
}

#[test]
fn never_introduced_v4_is_refused_by_map() {
    let (_session, snapshot, _control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let mut solver = Solver::new(crate::engine::theory::NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    while solver.num_vars() < 19 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let map = CurrentCertificateMap::new(
        solver
            .checked_selector_view(&snapshot, &transaction)
            .unwrap(),
    );
    let result = map.accepted_variable(Var(4), map.stream());
    eprintln!("base v4: {result:?}");
    assert_eq!(result, Err(CertificateError::InvalidDefinition));
    assert!(map.physical.is_empty());
}

fn bound_atom_fixture<R: CapturePolicy>(
    snapshot: &QuerySnapshot,
) -> Solver<
    crate::engine::theory::NoTheory,
    CheckingCertificate<'_, crate::engine::sat::certificate::NoLrat, R>,
> {
    let certificate = CheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    let mut solver = Solver::new_with_certificate(crate::engine::theory::NoTheory, certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 19 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    solver
}

fn assert_empty_terminal<R: CapturePolicy>(
    sink: &mut CheckingCertificate<'_, crate::engine::sat::certificate::NoLrat, R>,
) {
    let map = sink.current_map.as_ref().unwrap();
    assert!(map.variables.is_empty());
    assert!(map.physical.is_empty());
    assert!(map.introducing.is_empty());
    assert_eq!(
        map.accepted_variable(Var(17), map.stream()),
        Err(CertificateError::InvalidDefinition)
    );
    assert!(sink.failed.get());
    assert!(!sink.ready_for_search());
    let before = sink.checker.emitted_step_count();
    let step = sink.builder.step(CertificateRule::Delete {
        steps: Box::new([]),
    });
    assert!(sink.submit(step).is_none());
    assert_eq!(sink.checker.emitted_step_count(), before);
}

#[test]
fn checker_veto_atom_publishes_no_map() {
    let (_session, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(assert (= a a))(check-sat)",
    );
    let mut solver = bound_atom_fixture::<crate::engine::retained::RetainedTables>(&snapshot);
    let term = snapshot
        .term(snapshot.assertions()[0].term)
        .unwrap()
        .arguments[0];
    let sink = &mut solver.certificate;
    let step = sink.builder.step(CertificateRule::SatAtom {
        variable: 17,
        term: TermRef::Original(term),
    });
    assert!(sink.submit(step).is_none());
    assert_eq!(sink.checker.emitted_step_count(), 0);
    assert_eq!(sink.checker.sat_binding_count_for_test(), 0);
    assert_empty_terminal(sink);
}

#[test]
fn accepted_then_stopped_atom_publishes_no_map() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (_session, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let polls = Rc::new(Cell::new(0));
    let count = polls.clone();
    let control = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..crate::query::CheckLimits::default()
        },
        move || {
            count.set(count.get() + 1);
            if count.get() >= 2 {
                Duration::from_millis(1)
            } else {
                Duration::ZERO
            }
        },
    );
    let mut solver = bound_atom_fixture::<crate::engine::retained::RetainedTables>(&snapshot);
    let sink = &mut solver.certificate;
    sink.control = Some(&control);
    let step = sink.builder.step(CertificateRule::SatAtom {
        variable: 17,
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    assert!(sink.submit(step).is_none());
    assert_eq!(polls.get(), 2);
    assert_eq!(sink.checker.emitted_step_count(), 1);
    assert_eq!(sink.checker.sat_binding_count_for_test(), 1);
    assert_eq!(sink.stopped, Some(StopReason::TimedOut));
    assert_empty_terminal(sink);
}

struct RejectingCapture;
#[derive(Default)]
struct RejectingStorage(bool);
impl super::super::structural_capture::CaptureStorage for RejectingStorage {
    fn record(
        &mut self,
        _: &CertificateRule,
        _: AcceptedStepId,
        _: super::super::structural_capture::IntroductionRecipe,
        _: &crate::certify::CheckBinding,
        _: super::super::structural_capture::SubmissionDisposition,
    ) {
        self.0 = true;
    }
    fn reject(&mut self, _: crate::engine::retained::ReplayIncompatibility) {
        self.0 = true;
    }
    fn failure(&self) -> Option<crate::engine::retained::ReplayIncompatibility> {
        self.0
            .then_some(crate::engine::retained::ReplayIncompatibility::InvalidRecipe)
    }
    fn introductions(&self) -> &[super::super::structural_capture::IntroductionRecipe] {
        &[]
    }
}
impl CapturePolicy for RejectingCapture {
    const RETAIN: bool = true;
    type Source<'a> = &'a QuerySnapshot;
    type Storage = RejectingStorage;
    fn source(snapshot: &QuerySnapshot) -> Self::Source<'_> {
        snapshot
    }
    fn prepare(
        _: &Self::Storage,
        source: &Self::Source<'_>,
        rule: &CertificateRule,
    ) -> Result<
        Option<super::super::structural_capture::IntroductionRecipe>,
        crate::engine::retained::ReplayIncompatibility,
    > {
        <crate::engine::retained::RetainedTables as CapturePolicy>::prepare(
            &Default::default(),
            source,
            rule,
        )
    }
}

#[test]
fn accepted_then_capture_rejected_atom_publishes_no_map() {
    let (_session, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let mut solver = bound_atom_fixture::<RejectingCapture>(&snapshot);
    let sink = &mut solver.certificate;
    let step = sink.builder.step(CertificateRule::SatAtom {
        variable: 17,
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    assert!(sink.submit(step).is_none());
    assert!(sink.structural_capture.0);
    assert_eq!(sink.checker.emitted_step_count(), 1);
    assert_eq!(sink.checker.sat_binding_count_for_test(), 1);
    assert_empty_terminal(sink);
}

#[test]
fn atom_proposal_is_private_to_its_own_translation() {
    let (_session, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let mut solver = bound_atom_fixture::<()>(&snapshot);
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let rule = CertificateRule::SatAtom { variable: 17, term };
    let map = solver.certificate.current_map.as_mut().unwrap();
    let proposal = map.propose_atom(&rule).unwrap().unwrap();
    let mut other = CertificateRule::SatEqualityAtom {
        variable: 17,
        left: term,
        right: term,
    };
    assert_eq!(
        proposal.translate(&mut other),
        Err(CertificateError::InvalidDefinition)
    );
    assert_eq!(
        map.rule(&mut other),
        Err(CertificateError::InvalidDefinition)
    );
    assert_eq!(
        map.project(Var(17).pos().into()),
        Err(CertificateError::InvalidDefinition)
    );
    assert!(map.physical.is_empty());
    let step = solver.certificate.builder.step(rule);
    assert!(solver.certificate.submit(step).is_some());
}

#[test]
fn accepted_atom_reverse_physical_order_preserves_sealed_records_and_holes() {
    use super::super::structural_capture::IntroductionRecipe;
    use crate::engine::sat::certificate::AttachmentSink;
    let (_session, snapshot, _) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)");
    let mut solver = bound_atom_fixture::<crate::engine::retained::RetainedTables>(&snapshot);
    let root = snapshot.assertions()[0].term;
    let arguments = &snapshot.term(root).unwrap().arguments;
    let terms = [root, arguments[0], arguments[1]];
    let physical = [Var(18), Var(9), Var(4)];
    let count = solver.num_vars();
    let transaction = solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .transaction()
        .clone();
    let mut previous = CheckingCertificate::<
        crate::engine::sat::certificate::NoLrat,
        crate::engine::retained::RetainedTables,
    >::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    previous
        .bind_current_map(
            solver
                .certificate
                .current_map
                .as_ref()
                .unwrap()
                .view
                .clone(),
        )
        .unwrap();
    assert!(previous.atom(TermRef::Original(root), Var(5).pos()));
    assert_eq!(previous.checker.sat_binding_count_for_test(), 1);
    let previous_capture = previous
        .seal_structural_capture(transaction.clone())
        .unwrap();
    assert!(matches!(
        previous_capture.graph().introductions(),
        [IntroductionRecipe::Atom {
            variable: Var(5),
            ..
        }]
    ));
    drop(previous_capture);
    drop(previous);
    assert_eq!(solver.certificate.checker.sat_binding_count_for_test(), 0);
    let mut handles = Vec::new();
    for (dense, (&variable, &term)) in physical.iter().zip(&terms).enumerate() {
        let sink = &mut solver.certificate;
        let mut step = sink.builder.step(CertificateRule::SatAtom {
            variable: variable.0,
            term: TermRef::Original(term),
        });
        assert_eq!(
            sink.current_map
                .as_ref()
                .unwrap()
                .accepted_variable(variable, sink.replay_stream.as_ref().unwrap()),
            Err(CertificateError::InvalidDefinition)
        );
        let handle = sink.submit_ref(&mut step).unwrap();
        assert!(
            matches!(step.rule, CertificateRule::SatAtom { variable: raw, .. } if raw == variable.0)
        );
        handles.push(handle);
        let map = sink.current_map.as_ref().unwrap();
        assert_eq!(
            map.accepted_variable(variable, map.stream()),
            Ok(dense as u32)
        );
        assert_eq!(map.introducing[dense], handle);
        for positive in [false, true] {
            assert_eq!(
                map.project(SatLiteral {
                    variable: variable.0,
                    positive
                }),
                Ok(Some(SatLiteral {
                    variable: dense as u32,
                    positive
                }))
            );
        }
    }
    assert_eq!(solver.num_vars(), count);
    assert_eq!(solver.certificate.checker.sat_binding_count_for_test(), 3);
    let map = solver.certificate.current_map.as_ref().unwrap();
    assert_eq!(map.physical, physical);
    assert_eq!(map.introducing, handles);
    let shifts: std::collections::BTreeSet<_> = physical
        .iter()
        .enumerate()
        .map(|(dense, var)| var.0 - dense as u32)
        .collect();
    assert_eq!(shifts, [2, 8, 18].into_iter().collect());
    for hole in [Var(0), Var(1), Var(2), Var(3), Var(5), Var(6)] {
        assert_eq!(
            map.accepted_variable(hole, map.stream()),
            Err(CertificateError::InvalidDefinition)
        );
    }
    let carrier = solver
        .certificate
        .seal_structural_capture(transaction)
        .unwrap();
    let captured: Vec<_> = carrier
        .graph()
        .introductions()
        .iter()
        .map(|recipe| match recipe {
            IntroductionRecipe::Atom { variable, .. } => *variable,
            _ => panic!("only physical Atom records"),
        })
        .collect();
    assert_eq!(captured, physical);
}

fn scheduling_transport<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> crate::engine::sat::transport::AttachedRetainedSolver<
    'a,
    crate::engine::theory::NoTheory,
    CheckingCertificate<'a>,
> {
    let mut solver = bound_atom_fixture::<()>(snapshot);
    solver.certificate.control = Some(control);
    let (detached, _) = solver
        .detach_retained_for_check(snapshot, control, &[])
        .unwrap();
    let mut sink = CheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    let mut attached = detached.attach(sink, snapshot, control).unwrap();
    attached.bind_certificate_map(snapshot).unwrap();
    attached
}

#[test]
fn scheduling_all_four_entries_refuse_missing_selector_foreign_stale_and_broken_bindings() {
    use crate::certify::TransientCertificateFailure;
    use crate::engine::sat::certificate::AttachmentSink;
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let term = TermRef::Original(snapshot.assertions()[0].term);
    let expected = TransientCertificateFailure::rejected(CertificateError::InvalidDefinition);
    for entry in 0..4 {
        for damage in 0..7 {
            let mut attached = scheduling_transport(&snapshot, &control);
            let variable = match damage {
                0 => Var(4),
                1 => Var(0),
                _ => Var(17),
            };
            if damage >= 2 {
                assert!(attached.certificate().atom(term, variable.pos()));
            }
            match damage {
                2 | 3 => {
                    let mut other = scheduling_transport(&snapshot, &control);
                    assert!(other.certificate().atom(term, variable.pos()));
                    if damage == 2 {
                        attached.certificate().current_map = other.certificate().current_map.take();
                    } else {
                        let stale = other
                            .certificate()
                            .current_map
                            .as_ref()
                            .unwrap()
                            .view
                            .clone();
                        attached.certificate().current_map.as_mut().unwrap().view = stale;
                    }
                }
                4 => {
                    *attached
                        .certificate()
                        .current_map
                        .as_mut()
                        .unwrap()
                        .variables
                        .get_mut(&variable)
                        .unwrap() = 1;
                }
                5 => {
                    attached
                        .certificate()
                        .current_map
                        .as_mut()
                        .unwrap()
                        .physical[0] = Var(18);
                }
                6 => {
                    attached
                        .certificate()
                        .current_map
                        .as_mut()
                        .unwrap()
                        .introducing
                        .clear();
                }
                _ => {}
            }
            let before = attached.certificate().checker.emitted_step_count();
            match entry {
                0 => {
                    let sink = attached.certificate();
                    assert_eq!(
                        sink.current_map
                            .as_ref()
                            .unwrap()
                            .accepted_variable(variable, sink.replay_stream.as_ref().unwrap()),
                        Err(CertificateError::InvalidDefinition),
                        "damage {damage}"
                    );
                }
                1 => {
                    assert_eq!(
                        attached.certificate().schedule_current_variable(variable),
                        Err(expected),
                        "damage {damage}"
                    );
                }
                2 => {
                    assert_eq!(
                        attached.certificate().schedule_retained_variable(variable),
                        Err(
                            crate::engine::sat::certificate::ConsumptionError::Certificate(
                                expected
                            )
                        ),
                        "damage {damage}"
                    );
                }
                3 => {
                    assert_eq!(
                        attached.schedule_certificate_variable(variable),
                        Err(
                            crate::engine::sat::certificate::ConsumptionError::Certificate(
                                expected
                            )
                        ),
                        "damage {damage}"
                    );
                }
                _ => unreachable!(),
            }
            assert_eq!(attached.certificate().checker.emitted_step_count(), before);
            if entry != 0 {
                assert!(attached.certificate().failed.get());
            }
        }
    }
}

#[test]
fn prepare_variable_refreshes_bounds_without_introduction_and_duplicate_atom_is_terminal() {
    let (_session, snapshot, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let mut solver = bound_atom_fixture::<()>(&snapshot);
    let variable = solver.new_var();
    solver.freeze_var(variable);
    assert!(CheckingCertificate::prepare_variable(
        &mut solver,
        &snapshot,
        variable
    ));
    let map = solver.certificate.current_map.as_ref().unwrap();
    // The map's view stays frozen at the bind frontier; the live bound admits the new variable.
    assert!(map.view.limit() < solver.num_vars());
    assert_eq!(map.check_bounds(variable), Ok(()));
    assert!(map.variables.is_empty());
    assert!(map.physical.is_empty());
    assert!(map.introducing.is_empty());
    let term = TermRef::Original(snapshot.assertions()[0].term);
    assert!(solver.certificate.atom(term, variable.pos()));
    let before = solver.certificate.checker.emitted_step_count();
    assert!(!solver.certificate.atom(term, variable.pos()));
    assert_eq!(solver.certificate.checker.emitted_step_count(), before);
    assert_eq!(
        solver.certificate.current_map.as_ref().unwrap().physical,
        [variable]
    );
    assert!(solver.certificate.failed.get());
}

#[test]
fn retained_map_live_bound_advances_past_frozen_view_limit() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let frozen = encoder
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .view
        .limit();
    assert!(encoder.solver.num_vars() > frozen);
    let variable = encoder.solver.new_var();
    let map = encoder.solver.certificate.current_map.as_mut().unwrap();
    assert_eq!(
        map.check_bounds(variable),
        Err(CertificateError::InvalidDefinition)
    );
    map.advance_bound(variable.0 + 1);
    assert_eq!(map.check_bounds(variable), Ok(()));
}

#[test]
fn retained_map_live_bound_keeps_its_frontier_under_a_lower_advance() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let variable = encoder.solver.new_var();
    let map = encoder.solver.certificate.current_map.as_mut().unwrap();
    map.advance_bound(variable.0 + 1);
    map.advance_bound(variable.0);
    assert_eq!(map.check_bounds(variable), Ok(()));
}
