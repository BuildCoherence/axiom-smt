use super::super::structural_capture::{
    CaptureStorage, CapturedAtom, CapturedLiteral, CapturedTerm, IntroductionRecipe,
    TransientLinkTarget,
};
use super::retained_bound_witness_tests::bound_solver_with_theory;
use super::structural_capture_tests::rebuild_owned_introductions;
use super::*;
use crate::certify::QfUfNode;
use crate::engine::euf::{Euf, FuncId};
use crate::engine::retained::RetainedTables;

const AB: Var = Var(17);
const TARGET: Var = Var(18);
const CONJUNCTION: Var = Var(19);
const ALTERNATIVE: Var = Var(20);
const BC: Var = Var(21);
const TRUTH: Var = Var(22);
const TEST_VARIABLES: u32 = 23;

type LinkCertificate<'a> = CheckingCertificate<'a, sat::certificate::NoLrat, RetainedTables>;

pub(super) struct Fixture<'a> {
    pub(super) solver: Solver<Euf, LinkCertificate<'a>>,
    transaction: sat::retained::RetainedCheckId,
    local: ArtifactId,
    aliases: Vec<(Var, crate::term::Term)>,
}

pub(super) fn fixture<'a>(snapshot: &'a QuerySnapshot, control: &'a CheckControl) -> Fixture<'a> {
    let (mut solver, view) = bound_solver_with_theory::<RetainedTables, Euf>(
        snapshot,
        control,
        Euf::new(),
        TEST_VARIABLES,
    );
    let transaction = view.transaction().clone();
    let local = solver
        .admit_encoding_artifact(snapshot, local_metadata(snapshot))
        .unwrap();
    assert_ne!(local, ArtifactId::LOCAL);
    solver.set_artifact_context(local, local).unwrap();
    let mut fixture = Fixture {
        solver,
        transaction,
        local,
        aliases: Vec::new(),
    };
    assert!(fixture.solver.certificate.local_truth(
        snapshot,
        TRUTH.pos(),
        &local_metadata(snapshot)
    ));
    fixture.insert(snapshot, &[TRUTH.pos()], ClauseSource::LocalTruth, local);
    fixture
}

fn local_metadata(snapshot: &QuerySnapshot) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap()
}

impl Fixture<'_> {
    pub(super) fn atom(&mut self, snapshot: &QuerySnapshot, var: Var, term: crate::term::Term) {
        assert!(self
            .solver
            .certificate
            .atom(TermRef::Original(term), var.pos()));
        self.aliases.push((var, term));
        let node = snapshot.term(term).unwrap();
        if node.operator == Operator::Equal {
            assert!(self.solver.certificate.remember_equality(
                TermRef::Original(node.arguments[0]),
                TermRef::Original(node.arguments[1]),
                var.pos(),
            ));
            self.solver.set_theory_var(var);
        }
    }

    fn insert(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &[Lit],
        source: ClauseSource,
        artifact: ArtifactId,
    ) {
        assert!(self
            .solver
            .certificate
            .before_clause(body, source, artifact));
        let mut raw = body.to_vec();
        raw.extend_from_slice(self.solver.artifact_metadata(artifact).unwrap().guards());
        let emission = self
            .solver
            .bind_checked_raw_emission(snapshot, &self.transaction, &raw, artifact)
            .unwrap();
        assert!(self
            .solver
            .add_checked_raw_emission(snapshot, &self.transaction, emission)
            .unwrap());
    }

    pub(super) fn root(&mut self, snapshot: &QuerySnapshot, ordinal: usize, body: &[Lit]) {
        let assertion = snapshot.assertions()[ordinal].id;
        let metadata = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([assertion], snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_assertion(snapshot, assertion).unwrap()),
        )
        .unwrap();
        let artifact = self
            .solver
            .admit_guarded_artifact(snapshot, metadata)
            .unwrap();
        let metadata = self.solver.artifact_metadata(artifact).unwrap();
        let step = self
            .solver
            .certificate
            .builder
            .step(CertificateRule::SatRootLowering {
                occurrence: InputOccurrence::Assertion(assertion),
                clauses: Box::new([sat_clause(body)]),
            });
        assert!(
            self.solver
                .certificate
                .submit_clauses_metadata(step, ClauseSource::OriginalAssertion, &metadata)
                .is_some(),
            "{:?}",
            self.solver.certificate.failure
        );
        self.insert(snapshot, body, ClauseSource::OriginalAssertion, artifact);
    }

    fn conjunction(&mut self, snapshot: &QuerySnapshot, term: crate::term::Term) {
        self.aliases.push((CONJUNCTION, term));
        let arguments = snapshot
            .term(term)
            .unwrap()
            .arguments
            .iter()
            .copied()
            .map(TermRef::Original)
            .collect();
        let gate = self
            .solver
            .certificate
            .fresh_boolean(
                snapshot,
                FreshBoolean {
                    operator: Operator::And,
                    arguments,
                },
            )
            .unwrap();
        assert!(self.solver.certificate.atom(gate, CONJUNCTION.pos()));
        let mut clauses = vec![
            vec![CONJUNCTION.neg(), AB.pos()],
            vec![CONJUNCTION.neg(), TARGET.neg()],
            vec![CONJUNCTION.pos(), AB.neg(), TARGET.pos()],
        ];
        assert!(
            self.solver.certificate.default_definition(
                snapshot,
                DefaultDefinition {
                    term: TermRef::Original(term),
                    lit: CONJUNCTION.pos(),
                    auxiliaries: &[(CONJUNCTION.pos(), gate)],
                    direction: DefinitionDirection::Both,
                    clauses: &mut clauses,
                },
                &local_metadata(snapshot)
            ),
            "{:?}",
            self.solver.certificate.failure
        );
        for body in clauses {
            self.insert(snapshot, &body, ClauseSource::BooleanDefinition, self.local);
        }
    }

    fn accepted_body(&self, snapshot: &QuerySnapshot, raw: &[Lit]) -> Vec<CapturedLiteral> {
        raw.iter()
            .map(|lit| {
                let term = self
                    .aliases
                    .iter()
                    .find(|(var, _)| *var == lit.var())
                    .unwrap()
                    .1;
                CapturedLiteral {
                    atom: CapturedAtom::Term(CapturedTerm::Original(snapshot.ir_id(term).unwrap())),
                    positive: !lit.is_negated(),
                }
            })
            .collect()
    }

    fn assert_links(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &[Lit],
        artifact: ArtifactId,
        theory: bool,
        root: bool,
    ) {
        self.solver.certificate.promote_transient();
        let capture = &self.solver.certificate.structural_capture;
        let accepted = self.accepted_body(snapshot, body);
        let links: Vec<_> = capture
            .links()
            .iter()
            .filter(|link| match &link.target {
                TransientLinkTarget::RootUnit(unit) => root && body == [*unit],
                TransientLinkTarget::Clause(stored) => !root && same_literals(stored, body),
            })
            .collect();
        assert!(
            !links.is_empty(),
            "no link for {body:?}: {:?}",
            capture.links()
        );
        for link in links {
            assert_eq!(link.artifact, artifact);
            let clause = match &capture.introductions()[link.record] {
                IntroductionRecipe::Theory(record) if theory => record.clause.as_ref(),
                IntroductionRecipe::TrustedLearned { clause, .. } if !theory => clause.as_ref(),
                other => panic!("record {} has wrong kind: {other:?}", link.record),
            };
            assert_eq!(clause.len(), accepted.len());
            assert!(
                accepted.iter().all(|literal| clause.contains(literal)),
                "record {} differs: {clause:?} != {accepted:?}",
                link.record
            );
            let introductions = rebuild_owned_introductions::<sat::certificate::NoLrat>(
                snapshot,
                capture,
                UnsatEvidenceLevel::Lemma,
            );
            assert!(link.record < introductions);
        }
    }

    fn assert_census(
        &mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        body: &[Lit],
        artifact: ArtifactId,
    ) {
        self.solver.transient_backtrack_for_test();
        let mut census = self
            .solver
            .checked_census_for_test(snapshot, &self.transaction, control)
            .unwrap();
        assert!(
            (0..census.len()).any(|ordinal| {
                let occurrence = census.occurrence(ordinal).unwrap();
                let emission = census.emission(&occurrence).unwrap();
                emission.artifact() == artifact && same_literals(emission.raw(), body)
            }),
            "no census occurrence for {body:?} under {artifact:?}"
        );
    }
}

fn same_literals(a: &[Lit], b: &[Lit]) -> bool {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    a.sort_unstable();
    b.sort_unstable();
    a == b
}

#[test]
fn structural_link_root_theory_unit() {
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const q Bool)(assert (or (= a a) q))(check-sat)");
    let root = snapshot.term(snapshot.assertions()[0].term).unwrap();
    let equality = root.arguments[0];
    let q = root.arguments[1];
    let operand = snapshot.term(equality).unwrap().arguments[0];
    let mut fixture = fixture(&snapshot, &control);
    fixture.atom(&snapshot, AB, equality);
    fixture.atom(&snapshot, ALTERNATIVE, q);
    let euf = fixture.solver.theory_mut();
    let a = euf.app(FuncId(0), &[]);
    euf.bind_certificate_node(a, QfUfNode::Term(TermRef::Original(operand)));
    euf.register_eq(AB, a, a);
    let truth = euf.true_node();
    euf.register_bool(TRUTH, truth);
    fixture.solver.set_theory_var(TRUTH);
    fixture.root(&snapshot, 0, &[AB.pos(), ALTERNATIVE.pos()]);
    assert!(fixture.solver.certificate.ready_for_search());
    let activation = fixture.solver.certificate.activation_prefix();
    assert_eq!(
        fixture.solver.solve(&activation, &mut || false),
        SolveResult::Sat,
        "{:?}",
        fixture.solver.unknown_reason()
    );
    assert!(fixture.solver.certificate.failure.is_none());
    assert_eq!(
        fixture.solver.transient_unit_artifact_for_test(AB.pos()),
        Some(fixture.local)
    );
    fixture.assert_links(&snapshot, &[AB.pos()], fixture.local, true, true);
    fixture.solver.transient_backtrack_for_test();
    assert!(matches!(
        fixture
            .solver
            .checked_census_for_test(&snapshot, &fixture.transaction, &control),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::UnsupportedRoot
        ))
    ));
}

fn conflict_fixture<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    long: bool,
) -> Fixture<'a> {
    let root = snapshot.term(snapshot.assertions()[0].term).unwrap();
    let conjunction = root.arguments[0];
    let q = root.arguments[1];
    let operands = snapshot.term(conjunction).unwrap().arguments.clone();
    let ab = operands[0];
    let negated = operands[1];
    let target = snapshot.term(negated).unwrap().arguments[0];
    let ab_args = snapshot.term(ab).unwrap().arguments.clone();
    let target_args = snapshot.term(target).unwrap().arguments.clone();
    let a_term = ab_args[0];
    let b_term = ab_args[1];
    let mut fixture = fixture(snapshot, control);
    fixture.atom(snapshot, AB, ab);
    fixture.atom(snapshot, TARGET, target);
    fixture.atom(snapshot, ALTERNATIVE, q);
    assert!(fixture
        .solver
        .certificate
        .alias(TermRef::Original(negated), TARGET.neg()));
    let euf = fixture.solver.theory_mut();
    let a = euf.app(FuncId(0), &[]);
    let b = euf.app(FuncId(1), &[]);
    euf.bind_certificate_node(a, QfUfNode::Term(TermRef::Original(a_term)));
    euf.bind_certificate_node(b, QfUfNode::Term(TermRef::Original(b_term)));
    let c = if long {
        let c_term = snapshot.term(target_args[1]).unwrap().arguments[0];
        let c = euf.app(FuncId(2), &[]);
        euf.bind_certificate_node(c, QfUfNode::Term(TermRef::Original(c_term)));
        c
    } else {
        b
    };
    let fa = euf.app(FuncId(3), &[a]);
    let fc = euf.app(FuncId(3), &[c]);
    euf.bind_certificate_node(fa, QfUfNode::Term(TermRef::Original(target_args[0])));
    euf.bind_certificate_node(fc, QfUfNode::Term(TermRef::Original(target_args[1])));
    euf.register_eq(AB, a, b);
    euf.register_eq(TARGET, fa, fc);
    if long {
        let second = snapshot.term(snapshot.assertions()[1].term).unwrap();
        let bc = second.arguments[0];
        fixture.atom(snapshot, BC, bc);
        fixture.solver.theory_mut().register_eq(BC, b, c);
    }
    fixture.conjunction(snapshot, conjunction);
    fixture.root(snapshot, 0, &[CONJUNCTION.pos(), ALTERNATIVE.pos()]);
    if long {
        fixture.root(snapshot, 1, &[BC.pos(), ALTERNATIVE.pos()]);
    }
    assert!(fixture.solver.certificate.ready_for_search());
    fixture
}

fn run_conflict(long: bool) {
    let script = if long {
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (and (= a b) (not (= (f a) (f c)))) q))(assert (or (= b c) q))(check-sat)"
    } else {
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (and (= a b) (not (= (f a) (f b)))) q))(check-sat)"
    };
    let (_session, snapshot, control) = prepared_script(script);
    let mut fixture = conflict_fixture(&snapshot, &control, long);
    let activation = fixture.solver.certificate.activation_prefix();
    let decisions = if long {
        vec![BC.pos(), CONJUNCTION.pos()]
    } else {
        vec![CONJUNCTION.pos()]
    };
    let observation = sat::observe::Observation::start();
    let (learned, reason_artifact) = fixture
        .solver
        .transient_theory_decisions_for_test(&activation, &decisions);
    assert_eq!(reason_artifact, fixture.local);
    assert!(observation.take().iter().any(|event| matches!(event,
        sat::observe::Event::Learned(artifact, body) if *artifact == fixture.local && same_literals(body, &learned)
    )));
    drop(observation);
    let theory_body = if long {
        vec![AB.neg(), BC.neg(), TARGET.pos()]
    } else {
        vec![AB.neg(), TARGET.pos()]
    };
    assert_eq!(
        fixture
            .solver
            .transient_clause_artifact_for_test(&theory_body),
        Some(ArtifactId::LOCAL)
    );
    fixture.assert_links(&snapshot, &theory_body, ArtifactId::LOCAL, true, false);
    let expected_learned = if long {
        vec![CONJUNCTION.neg(), BC.neg()]
    } else {
        vec![CONJUNCTION.neg()]
    };
    assert!(
        same_literals(&learned, &expected_learned),
        "{learned:?} != {expected_learned:?}"
    );
    let stored = if long {
        ArtifactId::LOCAL
    } else {
        fixture.local
    };
    if long {
        assert_eq!(
            fixture.solver.transient_clause_artifact_for_test(&learned),
            Some(stored)
        );
    } else {
        assert_eq!(
            fixture
                .solver
                .transient_unit_artifact_for_test(CONJUNCTION.neg()),
            Some(stored)
        );
    }
    fixture.assert_links(&snapshot, &learned, stored, false, false);
    assert_eq!(
        fixture.solver.solve(&activation, &mut || false),
        SolveResult::Sat,
        "{:?}",
        fixture.solver.unknown_reason()
    );
    assert!(fixture.solver.certificate.failure.is_none());
    fixture.assert_census(&snapshot, &control, &theory_body, ArtifactId::LOCAL);
    fixture.assert_census(&snapshot, &control, &learned, stored);
}

#[test]
fn structural_link_two_reason_theory_conflict() {
    run_conflict(false);
}

#[test]
fn structural_link_two_reason_theory_conflict_long() {
    run_conflict(true);
}

fn run_local_explanation(cache: bool) {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const q Bool)(assert (or (and (= a b) (not (= (f a) (f b)))) q))(check-sat)"
    );
    let mut fixture = conflict_fixture(&snapshot, &control, false);
    let activation = fixture.solver.certificate.activation_prefix();
    let own_artifact =
        fixture
            .solver
            .transient_explanation_for_test(&activation, AB.pos(), TARGET.pos(), cache);
    assert_eq!(own_artifact, fixture.local);
    let body = [TARGET.pos(), AB.neg()];
    assert_eq!(
        fixture.solver.transient_clause_artifact_for_test(&body),
        Some(ArtifactId::LOCAL)
    );
    fixture.assert_links(&snapshot, &body, ArtifactId::LOCAL, true, false);
    fixture.solver.transient_backtrack_for_test();
    assert_eq!(
        fixture.solver.solve(&activation, &mut || false),
        SolveResult::Sat,
        "{:?}",
        fixture.solver.unknown_reason()
    );
    assert!(fixture.solver.certificate.failure.is_none());
    fixture.assert_census(&snapshot, &control, &body, ArtifactId::LOCAL);
}

#[test]
fn structural_link_cached_explanation_local_storage_artifact() {
    run_local_explanation(true);
}

#[test]
fn structural_link_uncached_explanation_local_storage_artifact() {
    run_local_explanation(false);
}
