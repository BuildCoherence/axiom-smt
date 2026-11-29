use super::*;
use crate::certify::{
    QfUfNode, QfUfOrderedStep, TheoryPayload, TransientCertificateFailure, TransientSite,
};
use crate::engine::euf::{Euf, FuncId};
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx};
use std::cell::RefCell;
use std::convert::Infallible;

#[derive(Clone, Copy, Debug)]
pub(super) enum Delivery {
    Natural,
    False,
    Lemma,
    Final,
    Nested,
    Stored {
        goal: Lit,
        antecedents: [Option<Lit>; 2],
    },
}

#[derive(Clone, Copy, Debug)]
enum PayloadFault {
    Length,
    Order,
    Foreign,
    DuplicateStep,
    MissingAfterFirst,
    InvalidNodesAfterFirst,
    InvalidStepsAfterFirst,
    PanicAfterFirst,
}

type BoundRequest = (Vec<Lit>, Vec<Option<u32>>);

pub(super) struct BoundEuf {
    pub(super) euf: Euf,
    delivery: Delivery,
    fault: Option<PayloadFault>,
    queued: Vec<Lit>,
    fired: bool,
    transaction: Option<sat::retained::RetainedCheckId>,
    requests: RefCell<Vec<BoundRequest>>,
}

impl BoundEuf {
    pub(super) fn new(euf: Euf, delivery: Delivery) -> Self {
        Self {
            euf,
            delivery,
            fault: None,
            queued: Vec::new(),
            fired: false,
            transaction: None,
            requests: RefCell::new(Vec::new()),
        }
    }
}

impl Theory for BoundEuf {
    type IncompleteReason = Infallible;
    fn push_level(&mut self) {
        self.euf.push_level();
    }
    fn pop_levels(&mut self, levels: u32) {
        self.euf.pop_levels(levels);
    }
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if let Delivery::Stored { goal, antecedents } = self.delivery {
            let last = antecedents
                .iter()
                .flatten()
                .map(|lit| lit.var().0)
                .chain([goal.var().0])
                .max()
                .unwrap();
            let values: Vec<_> = (0..=last)
                .flat_map(|index| [ctx.value(Var(index).pos()), ctx.value(Var(index).neg())])
                .collect();
            let mut discarded = crate::engine::theory::TheoryRequests::default();
            let mut witness_ctx = TheoryCtx::new(&values, ctx.level(), &mut discarded);
            self.euf.assert_lits(lits, &mut witness_ctx);
            if !self.fired
                && antecedents
                    .iter()
                    .flatten()
                    .all(|&lit| ctx.value(lit).is_true())
            {
                self.fired = true;
                let clause: Vec<_> = std::iter::once(goal)
                    .chain(antecedents.into_iter().flatten().map(|lit| !lit))
                    .collect();
                ctx.add_lemma(&clause);
            }
            return;
        }
        if matches!(self.delivery, Delivery::Final) {
            self.queued.extend_from_slice(lits);
            return;
        }
        if matches!(self.delivery, Delivery::False) {
            let premises: Vec<_> = lits
                .iter()
                .copied()
                .filter(|lit| lit.var() != Var(18))
                .collect();
            self.euf.assert_lits(&premises, ctx);
            if ctx.value(Var(17).pos()).is_true() {
                ctx.propagate(Var(18).pos());
            }
        } else {
            self.euf.assert_lits(lits, ctx);
        }
        if matches!(self.delivery, Delivery::Lemma)
            && !self.fired
            && ctx.value(Var(17).pos()).is_true()
        {
            self.fired = true;
            ctx.add_lemma(&[Var(18).pos(), Var(17).neg()]);
        }
        if matches!(self.delivery, Delivery::Nested)
            && !self.fired
            && ctx.value(Var(17).pos()).is_true()
            && ctx.value(Var(18).pos()).is_true()
        {
            self.fired = true;
            ctx.add_lemma(&[Var(20).pos(), Var(17).neg(), Var(18).neg()]);
        }
    }
    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Infallible> {
        if matches!(self.delivery, Delivery::Final) && !self.queued.is_empty() {
            let lits = std::mem::take(&mut self.queued);
            self.euf.assert_lits(&lits, ctx);
            return FinalCheck::Progress;
        }
        self.euf.final_check(ctx)
    }
    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        self.euf.explain(lit, out);
    }
    fn certificate_payload(&self, _: &[Lit]) -> Option<TheoryPayload> {
        panic!("bound consumer used the unbound payload hook");
    }
    fn certificate_payload_bound(
        &self,
        raw: &[Lit],
        positions: &[Option<u32>],
    ) -> Option<TheoryPayload> {
        self.requests
            .borrow_mut()
            .push((raw.to_vec(), positions.to_vec()));

        let repeated = self.requests.borrow().len() > 1;
        if repeated && matches!(self.fault, Some(PayloadFault::PanicAfterFirst)) {
            panic!("witness export interrupted");
        }
        if repeated && matches!(self.fault, Some(PayloadFault::MissingAfterFirst)) {
            return None;
        }
        let mut payload = self.euf.certificate_payload_bound(raw, positions)?;
        if repeated {
            let TheoryPayload::QfUfOrderedConflict { literals, steps } = &mut payload;
            match self.fault {
                Some(PayloadFault::InvalidNodesAfterFirst) => *literals = Box::new([]),
                Some(PayloadFault::InvalidStepsAfterFirst) => *steps = Box::new([]),
                _ => {}
            }
        }
        if repeated && matches!(self.fault, Some(PayloadFault::DuplicateStep)) {
            let TheoryPayload::QfUfOrderedConflict { steps, .. } = &mut payload;
            assert!(!steps.is_empty());
            let mut changed = steps.to_vec();
            changed.push(changed.last().unwrap().clone());
            *steps = changed.into();
        }

        let TheoryPayload::QfUfOrderedConflict { literals, .. } = &mut payload;
        if let Some(fault) = self.fault {
            let mut changed = literals.to_vec();
            match fault {
                PayloadFault::DuplicateStep
                | PayloadFault::MissingAfterFirst
                | PayloadFault::InvalidNodesAfterFirst
                | PayloadFault::InvalidStepsAfterFirst
                | PayloadFault::PanicAfterFirst => {}
                PayloadFault::Length => {
                    changed.pop();
                }
                PayloadFault::Order => {
                    changed.swap(0, 1);
                }
                PayloadFault::Foreign => {
                    let mut session = Session::new();
                    let truth = session.bool_const(true).unwrap();
                    session.assert(truth, None).unwrap();
                    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                    let mut builder = CertificateBuilder::new(&snapshot).unwrap();
                    let (term, _) = builder.fresh_term(
                        snapshot.bool_sort(),
                        Operator::BoolConst(true),
                        Box::new([]),
                    );
                    changed[0] = QfUfNode::Term(TermRef::Fresh(term));
                }
            }
            *literals = changed.into();
        }
        Some(payload)
    }
}

pub(super) fn bound_solver_with_theory<'a, R: CapturePolicy, T: Theory>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    theory: T,
    variables: u32,
) -> (
    Solver<T, CheckingCertificate<'a, sat::certificate::NoLrat, R>>,
    sat::retained::CheckedSelectorView,
) {
    let mut certificate = CheckingCertificate::<sat::certificate::NoLrat, R>::with_level(
        snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(theory, certificate);
    let token = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < variables {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver.checked_selector_view(snapshot, &token).unwrap();
    solver.certificate.bind_current_map(view.clone()).unwrap();
    (solver, view)
}

pub(super) fn bound_solver_with_retention<'a, R: CapturePolicy>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    theory: BoundEuf,
    variables: u32,
) -> (
    Solver<BoundEuf, CheckingCertificate<'a, sat::certificate::NoLrat, R>>,
    sat::retained::CheckedSelectorView,
) {
    let (mut solver, view) = bound_solver_with_theory::<R, _>(snapshot, control, theory, variables);
    solver.theory_mut().transaction = Some(view.transaction().clone());
    (solver, view)
}

fn bound_fixture<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    delivery: Delivery,
) -> (
    Solver<BoundEuf, CheckingCertificate<'a>>,
    sat::retained::CheckedSelectorView,
) {
    bound_fixture_with_retention::<()>(snapshot, control, delivery)
}

fn bound_fixture_with_retention<'a, R: CapturePolicy>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    delivery: Delivery,
) -> (
    Solver<BoundEuf, CheckingCertificate<'a, sat::certificate::NoLrat, R>>,
    sat::retained::CheckedSelectorView,
) {
    let (mut solver, view) = bound_solver_with_retention::<R>(
        snapshot,
        control,
        BoundEuf::new(Euf::new(), delivery),
        21,
    );
    let root = snapshot.term(snapshot.assertions()[0].term).unwrap();
    let ab = if root.operator == Operator::Equal {
        snapshot.assertions()[0].term
    } else {
        root.arguments[0]
    };
    let operands = snapshot.term(ab).unwrap().arguments.clone();
    let euf = &mut solver.theory_mut().euf;
    let a = euf.app(FuncId(0), &[]);
    let b = euf.app(FuncId(1), &[]);
    let fa = euf.app(FuncId(2), &[a]);
    let fb = euf.app(FuncId(2), &[b]);
    euf.register_eq(Var(17), a, b);
    euf.register_eq(Var(18), fa, fb);
    euf.bind_certificate_node(a, QfUfNode::Term(TermRef::Original(operands[0])));
    euf.bind_certificate_node(b, QfUfNode::Term(TermRef::Original(operands[1])));
    let target = snapshot
        .assertions()
        .iter()
        .map(|assertion| assertion.term)
        .find_map(|term| {
            let node = snapshot.term(term).unwrap();
            let term = if node.operator == Operator::Not {
                node.arguments[0]
            } else {
                term
            };
            let node = snapshot.term(term).unwrap();
            (node.operator == Operator::Equal
                && snapshot.term(node.arguments[0]).unwrap().arguments.len() == 1)
                .then_some(term)
        })
        .unwrap();
    let target_args = snapshot.term(target).unwrap().arguments.clone();
    solver
        .theory_mut()
        .euf
        .bind_certificate_node(fa, QfUfNode::Term(TermRef::Original(target_args[0])));
    solver
        .theory_mut()
        .euf
        .bind_certificate_node(fb, QfUfNode::Term(TermRef::Original(target_args[1])));
    for (var, term) in [(Var(17), ab), (Var(18), target)] {
        solver.set_theory_var(var);
        assert!(solver.certificate.atom(TermRef::Original(term), var.pos()));
        let args = snapshot.term(term).unwrap().arguments.clone();
        assert!(solver.certificate.remember_equality(
            TermRef::Original(args[0]),
            TermRef::Original(args[1]),
            var.pos()
        ));
    }
    for assertion in snapshot.assertions() {
        let node = snapshot.term(assertion.term).unwrap();
        if node.operator == Operator::Not {
            assert!(solver
                .certificate
                .alias(TermRef::Original(assertion.term), Var(18).neg()));
        }
    }
    assert!(solver.certificate.ready_for_search());
    (solver, view)
}

const CONGRUENCE: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)";

pub(super) fn input<R: CapturePolicy>(
    solver: &mut Solver<BoundEuf, CheckingCertificate<'_, sat::certificate::NoLrat, R>>,
    snapshot: &QuerySnapshot,
    ordinal: usize,
    clause: &[Lit],
) {
    let step = solver
        .certificate
        .builder
        .step(CertificateRule::SatRootLowering {
            occurrence: InputOccurrence::Assertion(snapshot.assertions()[ordinal].id),
            clauses: Box::new([sat_clause(clause)]),
        });
    assert!(
        solver
            .certificate
            .submit_clauses(step, ClauseSource::OriginalAssertion)
            .is_some(),
        "{:?}",
        solver.certificate.failure
    );
    assert!(solver.certificate.before_clause(
        clause,
        ClauseSource::OriginalAssertion,
        ArtifactId::LOCAL
    ));
    let token = solver.theory().transaction.clone().unwrap();
    let emission = solver
        .bind_checked_raw_emission(snapshot, &token, clause, ArtifactId::LOCAL)
        .unwrap();
    assert!(solver
        .add_checked_raw_emission(snapshot, &token, emission)
        .unwrap());
}

pub(super) fn assert_exact_bound_events(
    certificate: &CheckingCertificate<'_>,
    requests: &[BoundRequest],
) {
    let events = certificate.transient_theory_payloads();
    let submitted: Vec<_> = certificate
        .transient_raw()
        .iter()
        .filter(|(_, _, theory)| *theory)
        .collect();
    assert_eq!(requests.len(), events.len());
    assert_eq!(requests.len(), submitted.len());
    for (((raw, positions), (site, payload)), (raw_site, submitted, _)) in
        requests.iter().zip(events).zip(submitted)
    {
        assert_eq!(site, raw_site);
        assert_eq!(sat_clause(raw).as_ref(), submitted.as_slice());
        let TheoryPayload::QfUfOrderedConflict { literals, .. } = payload;
        assert_eq!(positions.len(), raw.len());
        assert_eq!(
            positions
                .iter()
                .filter(|position| position.is_some())
                .count(),
            literals.len()
        );
    }
}

fn requests_match_events(solver: &Solver<BoundEuf, CheckingCertificate<'_>>) {
    assert_exact_bound_events(&solver.certificate, &solver.theory().requests.borrow());
}

#[test]
fn retained_bound_ordered_witness_uses_current_aliases() {
    let _recording = super::super::enable_history_recording();
    for delivery in [
        Delivery::Natural,
        Delivery::False,
        Delivery::Lemma,
        Delivery::Final,
    ] {
        let (_session, snapshot, control) = prepared_script(CONGRUENCE);
        let (mut solver, view) = bound_fixture(&snapshot, &control, delivery);
        input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
        if !matches!(delivery, Delivery::Lemma) {
            input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
        }
        let result = solver.solve(view.activation(), &mut || false);
        assert_eq!(
            result,
            if matches!(delivery, Delivery::Lemma) {
                SolveResult::Sat
            } else {
                SolveResult::Unsat
            },
            "{delivery:?}: {:?}",
            solver.unknown_reason()
        );
        let site = match delivery {
            // The producer's submission is the conflict's only one: no guard or duplicate changes it.
            Delivery::Natural => TransientSite::RequestConflict,
            Delivery::False => TransientSite::FalsePropagation,
            Delivery::Lemma => TransientSite::CallbackLemma,
            Delivery::Final => TransientSite::TerminalConflict,
            Delivery::Nested | Delivery::Stored { .. } => unreachable!(),
        };
        assert!(
            solver.certificate.transient_sites().contains(&site),
            "{delivery:?}: {:?}",
            solver.certificate.transient_sites()
        );
        assert!(
            !matches!(delivery, Delivery::Natural)
                || !solver
                    .certificate
                    .transient_sites()
                    .contains(&TransientSite::TheoryConflict),
            "an unchanged conflict was checked again: {:?}",
            solver.certificate.transient_sites()
        );
        requests_match_events(&solver);
    }
}

#[test]
fn retained_bound_assumption_analysis_and_uncached_explanation() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    let mut assumptions = view.activation().to_vec();
    assumptions.extend([Var(17).pos(), Var(18).neg()]);
    assert_eq!(
        solver.solve(&assumptions, &mut || false),
        SolveResult::Unsat,
        "{:?}",
        solver.unknown_reason()
    );
    for site in [
        TransientSite::AssumptionAnalysis,
        TransientSite::UncachedExplanation,
    ] {
        assert!(
            solver.certificate.transient_sites().contains(&site),
            "{:?}",
            solver.certificate.transient_sites()
        );
    }
    requests_match_events(&solver);
}

#[test]
fn retained_bound_root_explanation() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Sat,
        "{:?}",
        solver.unknown_reason()
    );
    assert!(solver
        .certificate
        .transient_sites()
        .contains(&TransientSite::RootExplanation));
    requests_match_events(&solver);
}

#[test]
fn retained_bound_cached_and_uncached_real_consumers() {
    let _recording = super::super::enable_history_recording();
    for (body, site) in [
        ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))", TransientSite::CachedExplanation),
        ("(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-const r Bool)(declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (or (not (= (f a) (f c))) r))(check-sat-assuming (ab bc (not r)))", TransientSite::UncachedExplanation),
    ] {
        let (_session, snapshot, control) = prepared_script(&format!("(set-logic QF_UF){body}"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
        let requests = encoder.solver.theory_mut().observe_bound_certificate_requests();
        let (answer, certificate) = solve_with_encoder(&snapshot, &control, &mut EngineStats::default(), encoder, &mut Instant::now());
        assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
        assert!(certificate.transient_sites().contains(&site), "{:?}", certificate.transient_sites());
        assert_exact_bound_events(&certificate, &requests.lock().unwrap());
        let (answer, evidence) = certificate.finish_answer(answer);
        assert!(matches!(answer, EngineAnswer::Unsat(_)));
        assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma));
    }
}

#[test]
fn retained_bound_all_ordered_steps_and_nested_terms() {
    let _recording = super::super::enable_history_recording();
    let mut variants = [false; 5];
    for variant in 0..4 {
        let mut session = Session::new();
        let mut euf = Euf::new();
        let bool_sort = session.bool_sort();
        let sort = if variant == 3 {
            session.declare_sort("U").unwrap()
        } else {
            bool_sort
        };
        let mut terms = Vec::new();
        let mut nodes = Vec::new();
        for (i, name) in ["a", "b", "c", "d"].into_iter().enumerate() {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
            nodes.push(euf.app(FuncId(i as u32), &[]));
        }
        let inner = session.construct(Operator::Equal, &terms[..2]).unwrap();
        euf.register_eq(Var(19), nodes[0], nodes[1]);
        let inner_node = euf.var_atom_node(Var(19));
        let mut bindings = vec![(Var(19), inner)];
        let (goal, left, right, assumptions) = if variant < 2 {
            euf.register_bool(Var(17), nodes[0]);
            euf.register_bool(Var(18), nodes[1]);
            bindings.extend([(Var(17), terms[0]), (Var(18), terms[1])]);
            let other = usize::from(variant == 1);
            (
                session
                    .construct(Operator::Equal, &[inner, terms[other]])
                    .unwrap(),
                inner_node,
                nodes[other],
                vec![Var(17).pos(), Var(18).lit(variant == 1), Var(20).neg()],
            )
        } else {
            let u = session.declare_sort("R").unwrap();
            let f = session.declare("f", &[bool_sort], u).unwrap();
            if variant == 2 {
                let alias = session
                    .construct(Operator::Equal, &[inner, terms[2]])
                    .unwrap();
                euf.register_eq(Var(17), inner_node, nodes[2]);
                euf.register_bool(Var(18), nodes[2]);
                bindings.extend([(Var(17), alias), (Var(18), terms[2])]);
                let fa = session.apply(f, &[terms[0]]).unwrap();
                let fb = session.apply(f, &[terms[1]]).unwrap();
                let fan = euf.app(FuncId(4), &[nodes[0]]);
                let fbn = euf.app(FuncId(4), &[nodes[1]]);
                nodes.extend([fan, fbn]);
                terms.extend([fa, fb]);
                (
                    session.construct(Operator::Equal, &[fa, fb]).unwrap(),
                    fan,
                    fbn,
                    vec![Var(17).pos(), Var(18).pos(), Var(20).neg()],
                )
            } else {
                let reversed = session
                    .construct(Operator::Equal, &[terms[3], terms[2]])
                    .unwrap();
                euf.register_eq(Var(21), nodes[3], nodes[2]);
                let reversed_node = euf.var_atom_node(Var(21));
                let ac = session
                    .construct(Operator::Equal, &[terms[0], terms[3]])
                    .unwrap();
                let bd = session
                    .construct(Operator::Equal, &[terms[1], terms[2]])
                    .unwrap();
                euf.register_eq(Var(17), nodes[0], nodes[3]);
                euf.register_eq(Var(18), nodes[1], nodes[2]);
                bindings.extend([(Var(17), ac), (Var(18), bd), (Var(21), reversed)]);
                euf.bind_certificate_node(
                    reversed_node,
                    QfUfNode::Term(TermRef::Original(reversed)),
                );
                let fa = session.apply(f, &[inner]).unwrap();
                let fb = session.apply(f, &[reversed]).unwrap();
                let fan = euf.app(FuncId(4), &[inner_node]);
                let fbn = euf.app(FuncId(4), &[reversed_node]);
                nodes.extend([fan, fbn]);
                terms.extend([fa, fb]);
                (
                    session.construct(Operator::Equal, &[fa, fb]).unwrap(),
                    fan,
                    fbn,
                    vec![Var(17).pos(), Var(18).pos(), Var(20).neg()],
                )
            }
        };
        euf.register_eq(Var(20), left, right);
        bindings.push((Var(20), goal));
        for (node, term) in nodes.into_iter().zip(terms) {
            euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
        }
        euf.bind_certificate_node(inner_node, QfUfNode::Term(TermRef::Original(inner)));
        for (_, term) in &bindings {
            session.assert(*term, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut certificate = CheckingCertificate::new(&snapshot);
        certificate.control = Some(&control);
        let theory = BoundEuf {
            euf,
            delivery: if variant == 2 {
                Delivery::Nested
            } else {
                Delivery::Natural
            },
            fault: None,
            queued: Vec::new(),
            fired: false,
            transaction: None,
            requests: RefCell::new(Vec::new()),
        };
        let mut solver = Solver::new_with_certificate(theory, certificate);
        let token = solver
            .initialize_empty_retained_for_test(&snapshot)
            .unwrap();
        while solver.num_vars() < 22 {
            let var = solver.new_var();
            solver.freeze_var(var);
        }
        let view = solver.checked_selector_view(&snapshot, &token).unwrap();
        solver.certificate.bind_current_map(view.clone()).unwrap();
        for (var, term) in bindings {
            solver.set_theory_var(var);
            assert!(solver.certificate.atom(TermRef::Original(term), var.pos()));
        }
        assert!(solver.certificate.ready_for_search());
        let mut active = view.activation().to_vec();
        active.extend(assumptions);
        assert_eq!(
            solver.solve(&active, &mut || false),
            SolveResult::Unsat,
            "variant {variant}: {:?}",
            solver.unknown_reason()
        );
        requests_match_events(&solver);
        for (_, TheoryPayload::QfUfOrderedConflict { steps, .. }) in
            solver.certificate.transient_theory_payloads()
        {
            for step in steps {
                variants[match step {
                    QfUfOrderedStep::Congruence { swapped: false, .. } => 0,
                    QfUfOrderedStep::Congruence { swapped: true, .. } => 1,
                    QfUfOrderedStep::EqualityTrue { .. } => 2,
                    QfUfOrderedStep::EqualityFalse { .. } => 3,
                    QfUfOrderedStep::EqualityArguments { .. } => 4,
                }] = true;
            }
        }
    }
    assert_eq!(variants, [true; 5]);
}

#[test]
fn retained_bound_envelope_order_duplicates_and_erased_references() {
    use crate::certify::{TransientEvidence, TransientPayload};
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    for position in 0..=3 {
        let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
        let metadata = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], &snapshot).unwrap(),
            ValidityContext::SingleQuery(
                crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
            ),
        )
        .unwrap();
        let artifact = solver.admit_encoding_artifact(&snapshot, metadata).unwrap();
        let guards = solver
            .artifact_metadata(artifact)
            .unwrap()
            .guards()
            .to_vec();
        let semantic = [Var(17).neg(), Var(18).pos(), Var(17).neg()];
        let mut raw = semantic.to_vec();
        raw.splice(position..position, guards.iter().copied());
        let token = solver.theory().transaction.as_ref().unwrap().clone();
        let envelope = solver
            .bind_checked_raw_emission(&snapshot, &token, &raw, artifact)
            .unwrap();
        assert_eq!(envelope.raw(), raw);
        assert_eq!(envelope.semantic(), semantic);
        let payload = solver
            .theory()
            .certificate_payload_bound(envelope.raw(), envelope.positions())
            .unwrap();
        assert_eq!(
            solver.theory().requests.borrow().as_slice(),
            [(raw.clone(), envelope.positions().to_vec())]
        );
        assert_eq!(
            solver.certificate.check_transient(TransientEvidence {
                site: TransientSite::TheoryConflict,
                clause: sat_clause(envelope.raw()),
                payload: TransientPayload::Theory(Some(payload.clone()))
            }),
            Ok(())
        );
        let mut wrong_positions = envelope.positions().to_vec();
        wrong_positions[position] = Some(0);
        assert!(solver
            .theory()
            .certificate_payload_bound(&raw, &wrong_positions)
            .is_none());
        let euf = &solver.theory().euf;
        assert!(euf
            .certificate_payload_bound(&semantic, &[None, Some(0), Some(1)])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&[view.activation()[0]], &[None])
            .is_none());
        let mut positive_guard = semantic.to_vec();
        positive_guard.push(view.activation()[0]);
        assert!(euf
            .certificate_payload_bound(&positive_guard, &[Some(0), Some(1), Some(2), None])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&raw, &envelope.positions()[1..])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&semantic, &[Some(0), Some(1)])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&semantic, &[Some(1), Some(0), Some(2)])
            .is_none());
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        assert_eq!(literals.len(), 3);
        for changed in [
            TheoryPayload::QfUfOrderedConflict {
                literals: literals[..2].into(),
                steps: steps.clone(),
            },
            TheoryPayload::QfUfOrderedConflict {
                literals: {
                    let mut nodes = literals.to_vec();
                    nodes.swap(0, 1);
                    nodes.into()
                },
                steps: steps.clone(),
            },
        ] {
            assert_eq!(
                solver.certificate.check_transient(TransientEvidence {
                    site: TransientSite::TheoryConflict,
                    clause: sat_clause(&raw),
                    payload: TransientPayload::Theory(Some(changed))
                }),
                Err(TransientCertificateFailure::rejected(
                    crate::certify::CertificateError::InvalidQfUfWitness
                ))
            );
        }
    }
}

fn rejected_root(fault: u8) {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    match fault {
        0 => solver.theory_mut().euf.clear_certificate_nodes(),
        1 => {
            let (term, sign) = solver.certificate.sat_terms[18].unwrap();
            solver.certificate.sat_terms[18] = Some((term, !sign));
        }
        2 => solver.theory_mut().fault = Some(PayloadFault::Length),
        3 => solver.theory_mut().fault = Some(PayloadFault::Order),
        4 => solver.theory_mut().fault = Some(PayloadFault::Foreign),
        _ => unreachable!(),
    }
    let observer = sat::observe::Observation::start();
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unknown,
        "fault {fault}"
    );
    let expected = if fault == 0 {
        TransientCertificateFailure::MISSING_PAYLOAD
    } else {
        TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidQfUfWitness)
    };
    assert_eq!(
        solver.unknown_reason(),
        Some(sat::SolveUnknown::Certificate(expected)),
        "fault {fault}"
    );
    assert_eq!(solver.stats().learned_clauses, 0);
    let events = observer.take();
    assert!(!events.iter().any(|event| matches!(event, sat::observe::Event::Assigned(lit, _, _) if lit.var() == Var(18))), "fault {fault}: {events:?}");
    assert!(solver.failed_assumptions().is_empty());
    assert!(!events.iter().any(|event| matches!(
        event,
        sat::observe::Event::ExplanationStored(_, _) | sat::observe::Event::Learned(_, _)
    )));
    assert_eq!(solver.theory().requests.borrow().len(), 1);
}

#[test]
fn retained_bound_missing_alias_rejects_before_root_consumption() {
    rejected_root(0);
}
#[test]
fn retained_bound_wrong_sign_rejects_before_root_consumption() {
    rejected_root(1);
}
#[test]
fn retained_bound_wrong_length_rejects_before_root_consumption() {
    rejected_root(2);
}
#[test]
fn retained_bound_wrong_order_rejects_before_root_consumption() {
    rejected_root(3);
}
#[test]
fn retained_bound_foreign_fresh_rejects_before_root_consumption() {
    rejected_root(4);
}

#[test]
fn retained_bound_legitimate_admin_root_conflict_is_certified() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_retained_producer(&snapshot, &control, &dag);
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    let (answer, evidence) = certificate.finish_answer(answer);
    assert!(
        matches!(answer, EngineAnswer::Unsat(_)),
        "{}",
        answer_status(answer)
    );
    assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma));
}

#[test]
fn retained_bound_foreign_map_rejects_before_payload_or_pending_consumption() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    let (mut foreign_solver, foreign) = bound_fixture(&snapshot, &control, Delivery::Natural);
    assert!(!view.same_check(&foreign));
    solver.certificate.current_map = foreign_solver.certificate.current_map.take();
    solver.certificate.raw_pending = Some(vec![Var(18).pos(), Var(17).neg()]);
    let pending = solver.certificate.raw_pending.clone();
    let mut raw = pending.clone().unwrap();
    raw.extend(view.activation().iter().map(|lit| !*lit));
    assert_eq!(
        sat::certificate::AttachmentSink::check_retained_raw(
            &mut solver.certificate,
            &view,
            &sat_clause(&raw),
            &sat_clause(pending.as_ref().unwrap())
        ),
        Err(sat::certificate::ConsumptionError::Certificate(
            TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            )
        ))
    );
    assert_eq!(solver.certificate.raw_pending, pending);
    assert!(solver.theory().requests.borrow().is_empty());
    assert_eq!(solver.stats().learned_clauses, 0);
}

#[test]
fn retained_bound_foreign_map_rejects_before_real_theory_consumption() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    let (mut foreign_solver, foreign) = bound_fixture(&snapshot, &control, Delivery::Natural);
    assert!(!view.same_check(&foreign));
    solver.certificate.current_map = foreign_solver.certificate.current_map.take();
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unknown
    );
    assert_eq!(
        solver.unknown_reason(),
        Some(sat::SolveUnknown::Certificate(
            TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            )
        ))
    );
    assert!(solver.theory().requests.borrow().is_empty());
}

#[test]
fn retained_bound_issuer_fields_and_missing_context_reject_before_export() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (_, different, _) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    let (_, foreign) = bound_fixture(&snapshot, &control, Delivery::Natural);
    let token = view.transaction();
    solver.certificate.raw_pending = Some(vec![Var(18).pos(), Var(17).neg()]);
    let pending = solver.certificate.raw_pending.clone();
    let before = solver.consumers_for_test();
    let expected = Err(TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    ));
    assert_eq!(
        solver.certificate.check_projection_issuer(Some(token)),
        Ok(())
    );
    assert_eq!(solver.certificate.check_projection_issuer(None), expected);
    for corruption in 0..6 {
        let corrupted = token.corrupted_for_test(corruption, &different, foreign.transaction());
        assert_eq!(
            solver.certificate.check_projection_issuer(Some(&corrupted)),
            expected,
            "issuer field {corruption}"
        );
    }
    assert_eq!(solver.certificate.raw_pending, pending);
    assert_eq!(solver.consumers_for_test(), before);
    assert!(solver.theory().requests.borrow().is_empty());
}

#[test]
fn retained_bound_untransitioned_transaction_rejects_before_real_theory_consumption() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    solver.exhaust_retained_ordinals_for_test();
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unknown
    );
    assert_eq!(
        solver.unknown_reason(),
        Some(sat::SolveUnknown::Certificate(
            TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            )
        ))
    );
    assert!(solver.theory().requests.borrow().is_empty());
}

#[test]
fn retained_bound_forged_admin_prefix_rejects_before_consumption() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    let prefix = view.activation();
    let mut forged = vec![prefix[0], !prefix[0]];
    forged.extend_from_slice(&prefix[1..]);
    assert_eq!(solver.solve(&forged, &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(sat::SolveUnknown::Certificate(
            TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            )
        ))
    );
    assert!(solver.theory().requests.borrow().is_empty());
    assert!(solver.failed_assumptions().is_empty());
    assert_eq!(solver.stats().learned_clauses, 0);
}

#[test]
fn theory_event_root_conflict_and_terminal_validate_once() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
    let checks = solver.certificate.checker.ordered_checks;
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unsat
    );
    assert_eq!(solver.stats().theory_conflicts, 1);
    assert_eq!(solver.certificate.checker.ordered_checks - checks, 1);
    assert!(solver
        .certificate
        .transient_sites()
        .contains(&TransientSite::TerminalConflict));
    assert!(!solver.certificate.checker.theory_event_is_open());
    assert!(!solver.certificate.checker.theory_event_has_witness());
    requests_match_events(&solver);
}

#[test]
fn theory_event_equivalent_regenerated_steps_validate_again() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    solver.theory_mut().fault = Some(PayloadFault::DuplicateStep);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
    let checks = solver.certificate.checker.ordered_checks;
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unsat
    );
    // The conflict's producer submission builds the first witness; the root terminal check in
    // the same event regenerates it with a duplicate step and validates again.
    assert!(solver.theory().requests.borrow().len() >= 2);
    assert_eq!(solver.certificate.checker.ordered_checks - checks, 2);
    assert!(!solver.certificate.checker.theory_event_is_open());
}

#[test]
fn theory_event_missing_regenerated_witness_keeps_typed_failure() {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    solver.theory_mut().fault = Some(PayloadFault::MissingAfterFirst);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
    let checks = solver.certificate.checker.ordered_checks;
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unknown
    );
    assert_eq!(solver.certificate.checker.ordered_checks - checks, 1);
    assert!(matches!(
        solver.unknown_reason(),
        Some(crate::engine::sat::SolveUnknown::Certificate(_))
    ));
    assert!(!solver.certificate.checker.theory_event_is_open());
    assert!(!solver.certificate.checker.theory_event_has_witness());
}

#[test]
fn theory_event_long_conflict_closes_before_analysis() {
    let _recording = super::super::enable_history_recording();
    let mut script = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (U) U)".to_string();
    for index in 0..14 {
        script.push_str(&format!("(declare-const x{index} U)"));
    }
    for index in 0..13 {
        script.push_str(&format!("(assert (= x{index} x{}))", index + 1));
    }
    script.push_str("(assert (not (= (f x0) (f x13))))(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let (mut solver, view) = bound_solver_with_retention::<()>(
        &snapshot,
        &control,
        BoundEuf::new(Euf::new(), Delivery::Final),
        64,
    );
    let mut constants = Vec::new();
    for index in 0..13 {
        let args = snapshot
            .term(snapshot.assertions()[index].term)
            .unwrap()
            .arguments
            .clone();
        constants.push(args[0]);
        if index == 12 {
            constants.push(args[1]);
        }
    }
    let nodes: Vec<_> = (0..14)
        .map(|index| solver.theory_mut().euf.app(FuncId(index), &[]))
        .collect();
    for (&node, &term) in nodes.iter().zip(&constants) {
        solver
            .theory_mut()
            .euf
            .bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
    }
    for index in 0..13 {
        let var = Var(17 + index as u32);
        solver
            .theory_mut()
            .euf
            .register_eq(var, nodes[index], nodes[index + 1]);
        let term = snapshot.assertions()[index].term;
        solver.set_theory_var(var);
        assert!(solver.certificate.atom(TermRef::Original(term), var.pos()));
        assert!(solver.certificate.remember_equality(
            TermRef::Original(constants[index]),
            TermRef::Original(constants[index + 1]),
            var.pos()
        ));
    }
    let negative = snapshot.assertions()[13].term;
    let target = snapshot.term(negative).unwrap().arguments[0];
    let args = snapshot.term(target).unwrap().arguments.clone();
    let left = solver.theory_mut().euf.app(FuncId(100), &[nodes[0]]);
    let right = solver.theory_mut().euf.app(FuncId(100), &[nodes[13]]);
    for (node, term) in [(left, args[0]), (right, args[1])] {
        solver
            .theory_mut()
            .euf
            .bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
    }
    solver.theory_mut().euf.register_eq(Var(30), left, right);
    solver.set_theory_var(Var(30));
    assert!(solver
        .certificate
        .atom(TermRef::Original(target), Var(30).pos()));
    assert!(solver.certificate.remember_equality(
        TermRef::Original(args[0]),
        TermRef::Original(args[1]),
        Var(30).pos()
    ));
    assert!(solver
        .certificate
        .alias(TermRef::Original(negative), Var(30).neg()));
    assert!(solver.certificate.ready_for_search());
    let mut assumptions = view.activation().to_vec();
    assumptions.extend((17..30).map(|var| Var(var).pos()));
    assumptions.push(Var(30).neg());
    let checks = solver.certificate.checker.ordered_checks;
    assert_eq!(
        solver.solve(&assumptions, &mut || false),
        SolveResult::Unsat
    );
    assert_eq!(solver.stats().theory_conflicts, 1);
    assert_eq!(solver.certificate.checker.ordered_checks - checks, 1);
    let entries = super::super::history_recording::take_events();
    assert!(entries
        .iter()
        .any(|entry| entry.0 == TransientSite::LearnedClause));
    for (site, open) in entries {
        if matches!(
            site,
            TransientSite::LearnedClause
                | TransientSite::CachedExplanation
                | TransientSite::UncachedExplanation
        ) {
            assert!(!open, "{site:?} entered inside a conflict event");
        }
    }
}

#[test]
fn event_regenerated_invalid_nodes_preserve_rejection() {
    event_regenerated_invalid_payload(PayloadFault::InvalidNodesAfterFirst);
}

#[test]
fn event_regenerated_invalid_steps_preserve_rejection() {
    event_regenerated_invalid_payload(PayloadFault::InvalidStepsAfterFirst);
}

fn event_regenerated_invalid_payload(fault: PayloadFault) {
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    solver.theory_mut().fault = Some(fault);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
    assert_eq!(
        solver.solve(view.activation(), &mut || false),
        SolveResult::Unknown
    );
    assert!(matches!(
        solver.unknown_reason(),
        Some(sat::SolveUnknown::Certificate(_))
    ));
}

#[test]
fn event_witness_is_cleared_after_unwind() {
    let _recording = super::super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(CONGRUENCE);
    let (mut solver, view) = bound_fixture(&snapshot, &control, Delivery::Natural);
    solver.theory_mut().fault = Some(PayloadFault::PanicAfterFirst);
    input(&mut solver, &snapshot, 0, &[Var(17).pos()]);
    input(&mut solver, &snapshot, 1, &[Var(18).neg()]);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        solver.solve(view.activation(), &mut || false)
    }));
    assert!(result.is_err());
    assert!(!solver.certificate.checker.theory_event_has_witness());
    assert!(!solver.certificate.checker.theory_event_is_open());
    let raw = &solver
        .certificate
        .transient_raw
        .iter()
        .find(|row| row.0 == TransientSite::RequestConflict)
        .unwrap()
        .1;
    let clause = raw
        .iter()
        .map(|lit| {
            let &(term, sign) = solver.certificate.sat_terms[lit.variable as usize]
                .as_ref()
                .unwrap();
            crate::certify::Literal {
                atom: crate::certify::AtomRef::Term(term),
                positive: lit.positive == sign,
            }
        })
        .collect();
    let payload = solver
        .certificate
        .transient_theory_payloads
        .iter()
        .find(|row| row.0 == TransientSite::RequestConflict)
        .unwrap()
        .1
        .clone();
    let step = solver
        .certificate
        .builder
        .theory_lemma(clause, payload, ScopeId::FULL);
    let checks = solver.certificate.checker.ordered_checks;
    assert!(matches!(
        solver.certificate.checker.submit_consumed_ref(&step),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(solver.certificate.checker.ordered_checks - checks, 1);
}
