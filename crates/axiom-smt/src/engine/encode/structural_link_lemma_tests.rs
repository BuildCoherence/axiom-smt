use super::super::structural_capture::{
    CapturedAtom, CapturedLiteral, CapturedTerm, IntroductionRecipe, TransientLinkTarget,
};
use super::retained_bound_witness_tests::{bound_solver_with_retention, BoundEuf, Delivery};
use super::structural_capture_tests::rebuild_owned_introductions;
use super::*;
use crate::certify::QfUfNode;
use crate::engine::euf::{Euf, FuncId};
use crate::engine::retained::RetainedTables;

const AB: Var = Var(17);
const BC: Var = Var(18);
const TARGET: Var = Var(20);
const ALTERNATIVE: Var = Var(21);
const VARIABLES: u32 = 22;

type LinkCertificate<'a> = CheckingCertificate<'a, sat::certificate::NoLrat, RetainedTables>;

fn same_literals(a: &[Lit], b: &[Lit]) -> bool {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

fn root_admission_setup(
    solver: &mut Solver<BoundEuf, LinkCertificate<'_>>,
    snapshot: &QuerySnapshot,
    ordinal: usize,
    body: &[Lit],
) -> (ArtifactId, Vec<Lit>) {
    let assertion = snapshot.assertions()[ordinal].id;
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_snapshot([assertion], snapshot).unwrap(),
        ValidityContext::Scoped(ScopeToken::for_assertion(snapshot, assertion).unwrap()),
    )
    .unwrap();
    let artifact = solver.admit_guarded_artifact(snapshot, metadata).unwrap();
    let metadata = solver.artifact_metadata(artifact).unwrap();
    let step = solver
        .certificate
        .builder
        .step(CertificateRule::SatRootLowering {
            occurrence: InputOccurrence::Assertion(assertion),
            clauses: Box::new([sat_clause(body)]),
        });
    assert!(
        solver
            .certificate
            .submit_clauses_metadata(step, ClauseSource::OriginalAssertion, &metadata)
            .is_some(),
        "{:?}",
        solver.certificate.failure
    );
    assert!(solver
        .certificate
        .before_clause(body, ClauseSource::OriginalAssertion, artifact));
    let mut raw = body.to_vec();
    raw.extend_from_slice(metadata.guards());
    (artifact, raw)
}

fn insert_root(
    solver: &mut Solver<BoundEuf, LinkCertificate<'_>>,
    snapshot: &QuerySnapshot,
    transaction: &sat::retained::RetainedCheckId,
    ordinal: usize,
    body: &[Lit],
) {
    let (artifact, raw) = root_admission_setup(solver, snapshot, ordinal, body);
    let emission = solver
        .bind_checked_raw_emission(snapshot, transaction, &raw, artifact)
        .unwrap();
    assert!(solver
        .add_checked_raw_emission(snapshot, transaction, emission)
        .unwrap());
}

fn run_lemma(width: usize) {
    let script = match width {
        1 => "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (= a b) q))(assert (or (= (f a) (f a)) q))(check-sat)",
        2 => "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (= a b) q))(assert (or (= (f a) (f b)) q))(check-sat)",
        3 => "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (= a b) q))(assert (or (= b c) q))(assert (or (= (f a) (f c)) q))(check-sat)",
        _ => unreachable!(),
    };
    let (_session, snapshot, control) = prepared_script(script);
    let roots: Vec<_> = snapshot
        .assertions()
        .iter()
        .map(|assertion| snapshot.term(assertion.term).unwrap())
        .collect();
    let ab = roots[0].arguments[0];
    let target = roots[roots.len() - 1].arguments[0];
    let q = roots[0].arguments[1];
    let ab_args = snapshot.term(ab).unwrap().arguments.clone();
    let target_args = snapshot.term(target).unwrap().arguments.clone();
    let mut euf = Euf::new();
    let a = euf.app(FuncId(0), &[]);
    let b = euf.app(FuncId(1), &[]);
    let fa = euf.app(FuncId(3), &[a]);
    let right = if width == 1 {
        a
    } else if width == 2 {
        b
    } else {
        euf.app(FuncId(2), &[])
    };
    let image_right = euf.app(FuncId(3), &[right]);
    for (node, term) in [
        (a, ab_args[0]),
        (b, ab_args[1]),
        (fa, target_args[0]),
        (image_right, target_args[1]),
    ] {
        euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
    }
    let mut aliases = vec![(AB, ab), (TARGET, target), (ALTERNATIVE, q)];
    euf.register_eq(AB, a, b);
    euf.register_eq(TARGET, fa, image_right);
    if width == 3 {
        let bc = roots[1].arguments[0];
        let c_term = snapshot.term(bc).unwrap().arguments[1];
        euf.bind_certificate_node(right, QfUfNode::Term(TermRef::Original(c_term)));
        euf.register_eq(BC, b, right);
        aliases.push((BC, bc));
    }
    let antecedents = [
        if width > 1 { Some(AB.pos()) } else { None },
        if width == 3 { Some(BC.pos()) } else { None },
    ];
    let theory = BoundEuf::new(
        euf,
        Delivery::Stored {
            goal: TARGET.pos(),
            antecedents,
        },
    );
    let (mut solver, view) =
        bound_solver_with_retention::<RetainedTables>(&snapshot, &control, theory, VARIABLES);
    let local = solver
        .admit_encoding_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::Local,
            )
            .unwrap(),
        )
        .unwrap();
    assert_ne!(local, ArtifactId::LOCAL);
    solver.set_artifact_context(local, local).unwrap();
    for &(var, term) in &aliases {
        assert!(solver.certificate.atom(TermRef::Original(term), var.pos()));
        let node = snapshot.term(term).unwrap();
        if node.operator == Operator::Equal {
            solver.set_theory_var(var);
            assert!(solver.certificate.remember_equality(
                TermRef::Original(node.arguments[0]),
                TermRef::Original(node.arguments[1]),
                var.pos()
            ));
        }
    }
    let transaction = view.transaction().clone();
    insert_root(
        &mut solver,
        &snapshot,
        &transaction,
        0,
        &[AB.pos(), ALTERNATIVE.pos()],
    );
    if width == 3 {
        insert_root(
            &mut solver,
            &snapshot,
            &transaction,
            1,
            &[BC.pos(), ALTERNATIVE.pos()],
        );
    }
    insert_root(
        &mut solver,
        &snapshot,
        &transaction,
        roots.len() - 1,
        &[TARGET.pos(), ALTERNATIVE.pos()],
    );
    assert!(solver.certificate.ready_for_search());
    let mut assumptions = view.activation().to_vec();
    assumptions.push(AB.pos());
    if width == 3 {
        assumptions.push(BC.pos());
    }
    assert_eq!(
        solver.solve(&assumptions, &mut || false),
        SolveResult::Sat,
        "{:?}",
        solver.unknown_reason()
    );
    assert!(solver.certificate.failure.is_none());
    assert_eq!(solver.stats().theory_lemmas, 1);
    assert_lemma(
        &mut solver,
        &snapshot,
        &control,
        &transaction,
        local,
        &aliases,
        antecedents,
    );
}

fn assert_lemma(
    solver: &mut Solver<BoundEuf, LinkCertificate<'_>>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    transaction: &sat::retained::RetainedCheckId,
    local: ArtifactId,
    aliases: &[(Var, crate::term::Term)],
    antecedents: [Option<Lit>; 2],
) {
    let width = antecedents.iter().flatten().count() + 1;
    let body: Vec<_> = std::iter::once(TARGET.pos())
        .chain(antecedents.into_iter().flatten().map(|lit| !lit))
        .collect();
    let stored = if width == 1 { local } else { ArtifactId::LOCAL };
    assert_eq!(
        if width == 1 {
            solver.transient_unit_artifact_for_test(TARGET.pos())
        } else {
            solver.transient_clause_artifact_for_test(&body)
        },
        Some(stored)
    );
    let capture = &solver.certificate.structural_capture;
    let expected: Vec<_> = body
        .iter()
        .map(|lit| CapturedLiteral {
            atom: CapturedAtom::Term(CapturedTerm::Original(
                snapshot
                    .ir_id(aliases.iter().find(|(var, _)| *var == lit.var()).unwrap().1)
                    .unwrap(),
            )),
            positive: !lit.is_negated(),
        })
        .collect();
    let records: Vec<_> = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| {
            let (clause, theory) = match recipe {
                IntroductionRecipe::Theory(record) => (record.clause.as_ref(), true),
                IntroductionRecipe::TrustedLearned { clause, .. } => (clause.as_ref(), false),
                _ => return None,
            };
            (clause.len() == expected.len()
                && expected.iter().all(|literal| clause.contains(literal)))
            .then_some((index, theory))
        })
        .collect();
    assert_eq!(records.iter().filter(|(_, theory)| *theory).count(), 1);
    assert_eq!(
        records.iter().filter(|(_, theory)| !*theory).count(),
        if width == 1 { 1 } else { 2 }
    );
    for (record, _) in records {
        let links: Vec<_> = capture
            .links()
            .iter()
            .filter(|link| link.record == record)
            .collect();
        assert_eq!(links.len(), 1, "record {record}: {:?}", capture.links());
        assert_eq!(links[0].artifact, stored);
        match &links[0].target {
            TransientLinkTarget::Clause(target) => assert!(same_literals(target, &body)),
            other => panic!("lemma has wrong target: {other:?}"),
        }
    }
    assert!(
        rebuild_owned_introductions::<sat::certificate::NoLrat>(
            snapshot,
            capture,
            UnsatEvidenceLevel::Lemma
        ) >= capture.introductions().len()
    );
    solver.transient_backtrack_for_test();
    if width == 1 {
        assert!(matches!(
            solver.checked_census_for_test(snapshot, transaction, control),
            Err(crate::engine::retained::RetainedPreparationError::Rejected(
                crate::engine::retained::ReuseRejection::UnsupportedRoot
            ))
        ));
        return;
    }
    let mut census = solver
        .checked_census_for_test(snapshot, transaction, control)
        .unwrap();
    assert!(
        (0..census.len()).any(|ordinal| {
            let occurrence = census.occurrence(ordinal).unwrap();
            let emission = census.emission(&occurrence).unwrap();
            emission.artifact() == stored && same_literals(emission.raw(), &body)
        }),
        "stored lemma missing from census"
    );
}

#[test]
fn structural_link_lemma_unit() {
    run_lemma(1);
}

#[test]
fn structural_link_lemma_binary() {
    run_lemma(2);
}

#[test]
fn structural_link_lemma_long() {
    run_lemma(3);
}

const ADMISSION_SCRIPT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (= a b) q))(assert (or (= (f a) (f a)) q))(check-sat)";

fn linked_admission_fixture<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> (
    Solver<BoundEuf, CheckingCertificate<'a, sat::certificate::NoLrat, RetainedTables>>,
    sat::retained::CheckedSelectorView,
) {
    let roots: Vec<_> = snapshot
        .assertions()
        .iter()
        .map(|assertion| snapshot.term(assertion.term).unwrap())
        .collect();
    let ab = roots[0].arguments[0];
    let target = roots[roots.len() - 1].arguments[0];
    let q = roots[0].arguments[1];
    let ab_args = snapshot.term(ab).unwrap().arguments.clone();
    let target_args = snapshot.term(target).unwrap().arguments.clone();
    let mut euf = Euf::new();
    let a = euf.app(FuncId(0), &[]);
    let b = euf.app(FuncId(1), &[]);
    let fa = euf.app(FuncId(3), &[a]);
    let right = a;
    let image_right = euf.app(FuncId(3), &[right]);
    for (node, term) in [
        (a, ab_args[0]),
        (b, ab_args[1]),
        (fa, target_args[0]),
        (image_right, target_args[1]),
    ] {
        euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
    }
    let aliases = vec![(AB, ab), (TARGET, target), (ALTERNATIVE, q)];
    euf.register_eq(AB, a, b);
    euf.register_eq(TARGET, fa, image_right);
    let antecedents: [Option<Lit>; 2] = [None, None];
    let theory = BoundEuf::new(
        euf,
        Delivery::Stored {
            goal: TARGET.pos(),
            antecedents,
        },
    );
    let (mut solver, view) =
        bound_solver_with_retention::<RetainedTables>(snapshot, control, theory, VARIABLES);
    let local = solver
        .admit_encoding_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::Local,
            )
            .unwrap(),
        )
        .unwrap();
    assert_ne!(local, ArtifactId::LOCAL);
    solver.set_artifact_context(local, local).unwrap();
    for &(var, term) in &aliases {
        assert!(solver.certificate.atom(TermRef::Original(term), var.pos()));
        let node = snapshot.term(term).unwrap();
        if node.operator == Operator::Equal {
            solver.set_theory_var(var);
            assert!(solver.certificate.remember_equality(
                TermRef::Original(node.arguments[0]),
                TermRef::Original(node.arguments[1]),
                var.pos()
            ));
        }
    }
    (solver, view)
}

#[test]
fn admission_reference_counter_respects_the_switch() {
    let (_session, snapshot, control) = prepared_script(ADMISSION_SCRIPT);
    let (mut solver, view) = linked_admission_fixture(&snapshot, &control);
    let transaction = view.transaction().clone();

    // Switch set: the admission reference is skipped, the counter holds, the
    // admission still succeeds.
    let (first, raw_first) =
        root_admission_setup(&mut solver, &snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    let before = crate::engine::recompute_switch::admission_references();
    let switch = crate::engine::recompute_switch::set_off_for_test(true);
    let result = solver.admit_checked_raw_emission(&snapshot, &transaction, &raw_first, first);
    drop(switch);
    assert!(result.is_ok(), "{result:?}");
    assert_eq!(
        crate::engine::recompute_switch::admission_references(),
        before,
        "admission reference ran with the switch set"
    );

    // Switch unset: the admission reference runs, the counter climbs, the
    // admission succeeds the same way.
    let (second, raw_second) = root_admission_setup(
        &mut solver,
        &snapshot,
        1,
        &[TARGET.pos(), ALTERNATIVE.pos()],
    );
    let before = crate::engine::recompute_switch::admission_references();
    let switch = crate::engine::recompute_switch::set_off_for_test(false);
    let result = solver.admit_checked_raw_emission(&snapshot, &transaction, &raw_second, second);
    drop(switch);
    assert!(result.is_ok(), "{result:?}");
    assert!(
        crate::engine::recompute_switch::admission_references() > before,
        "admission reference did not run with the switch unset"
    );
}

#[test]
fn borrowed_admission_refuses_a_stale_held_transaction_before_the_sink() {
    let (_session, snapshot, control) = prepared_script(ADMISSION_SCRIPT);
    let (mut solver, view) = linked_admission_fixture(&snapshot, &control);
    let transaction = view.transaction().clone();
    let stale = transaction.corrupted_for_test(3, &snapshot, &transaction);
    let (artifact, raw) =
        root_admission_setup(&mut solver, &snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    let before = solver.consumers_for_test();
    let result = solver.admit_checked_raw_emission(&snapshot, &stale, &raw, artifact);
    assert!(result.is_err(), "{result:?}");
    assert_eq!(
        solver.consumers_for_test(),
        before,
        "the sink recorded an admission for a held transaction the first load refused"
    );
}

#[test]
fn borrowed_admission_captures_the_admitted_clause_artifact() {
    let (_session, snapshot, control) = prepared_script(ADMISSION_SCRIPT);
    let (mut solver, view) = linked_admission_fixture(&snapshot, &control);
    let transaction = view.transaction().clone();
    let (artifact, raw) =
        root_admission_setup(&mut solver, &snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    assert!(solver
        .admit_checked_raw_emission(&snapshot, &transaction, &raw, artifact)
        .unwrap());
    assert!(
        solver
            .certificate
            .structural_capture
            .artifacts()
            .iter()
            .any(|a| a.id == artifact),
        "root capture did not record the admitted clause's artifact"
    );
}

#[test]
fn borrowed_admission_refuses_an_artifact_whose_guards_were_cleared() {
    let (_session, snapshot, control) = prepared_script(ADMISSION_SCRIPT);
    let (mut solver, view) = linked_admission_fixture(&snapshot, &control);
    let transaction = view.transaction().clone();
    let (artifact, raw) =
        root_admission_setup(&mut solver, &snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    solver.clear_retained_artifact_guards_for_test(artifact);
    let before = solver.consumers_for_test();
    let result = solver.admit_checked_raw_emission(&snapshot, &transaction, &raw, artifact);
    assert!(result.is_err(), "{result:?}");
    assert_eq!(
        solver.consumers_for_test(),
        before,
        "the native guarded insertion admitted a clause whose required guards were cleared"
    );
}

#[test]
fn borrowed_admission_captures_the_artifact_when_the_owner_is_conflicted() {
    let (_session, snapshot, control) = prepared_script(ADMISSION_SCRIPT);
    let (mut solver, view) = linked_admission_fixture(&snapshot, &control);
    let transaction = view.transaction().clone();
    let (artifact, raw) =
        root_admission_setup(&mut solver, &snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    // The owner already conflicts: the native insertion refuses before root
    // normalization, so only the admission's own capture records the artifact.
    solver.invalidate_retained_owner_for_test();
    assert!(!solver
        .admit_checked_raw_emission(&snapshot, &transaction, &raw, artifact)
        .unwrap());
    assert!(
        solver
            .certificate
            .structural_capture
            .artifacts()
            .iter()
            .any(|a| a.id == artifact),
        "capture did not record the admitted clause's artifact after the insertion refused the conflicted owner"
    );
}
