use super::tests::prepared_script;
use super::*;

fn assert_checked_answer(body: &str, expected_sat: bool) {
    let script = format!("(set-logic QF_UF){body}(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let unchecked = solve(&snapshot, &control, &mut EngineStats::default());
    let (checked, certificate) = solve_with_certificate(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        CheckingCertificate::new(&snapshot),
    );
    assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
    for answer in [unchecked, checked.without_certificate().unwrap()] {
        match answer {
            EngineAnswer::Sat(_) => assert!(expected_sat),
            EngineAnswer::Unsat(_) => assert!(!expected_sat),
            _ => panic!("EUF query did not produce a conclusive answer"),
        }
    }
}

#[test]
fn pending_clause_matches_exactly() {
    let a = Var(1).lit(false);
    let b = Var(2).lit(true);
    let c = Var(3).lit(false);
    for pending in [
        PendingClause::Original(vec![a, b]),
        PendingClause::Encoded(sat_clause(&[a, b])),
    ] {
        assert!(pending.matches(&[a, b]));
        assert!(!pending.matches(&[a]));
        assert!(!pending.matches(&[a, b, c]));
        assert!(!pending.matches(&[b, a]));
        assert!(!pending.matches(&[!a, b]));
        assert!(!pending.matches(&[a, c]));
        assert!(!pending.matches(&[]));
    }
}

#[test]
fn checked_euf_transitivity_matches_disabled_certificate() {
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
         (declare-const d U)(declare-fun f (U) U)\
         (assert (or (and (= a b) (= b c)) (and (= a d) (= d c))))\
         (assert (distinct (f a) (f c)))",
        false,
    );
}

#[test]
fn checked_euf_nested_congruence_matches_disabled_certificate() {
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
         (declare-fun f (U) U)(declare-fun g (U U) U)\
         (assert (or (= a b) (= a c)))\
         (assert (distinct (g (f a) a) (g (f b) b)))\
         (assert (distinct (g (f a) a) (g (f c) c)))",
        false,
    );
}

#[test]
fn checked_euf_predicate_values_match_disabled_certificate() {
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
         (declare-fun p (U) Bool)(assert (or (= a b) (= a c)))\
         (assert (p a))(assert (not (p b)))(assert (not (p c)))",
        false,
    );
    assert_checked_answer(
        "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)\
         (assert (distinct (f true) (f false) (f p)))",
        false,
    );
}

#[test]
fn checked_euf_negative_equality_propagation_matches_disabled_certificate() {
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
         (declare-fun f (U) U)(assert (or (= a b) (= a c)))\
         (assert (distinct (f a) (f b)))",
        true,
    );
}

#[test]
fn checked_symmetry_euf_conflicts_bind_orbit_equalities() {
    let _recording = super::enable_history_recording();
    use crate::certify::{QfUfNode, QfUfTerm, TheoryPayload};

    for &(name, script, expected) in tests::cases::SYMMETRY_CASES {
        let (_session, snapshot, control) = prepared_script(script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let (breaking, _) =
            symmetry::symmetry_breaking_with_witnesses(&dag, &SymmetryBudget::default());
        let pairs: Vec<_> = breaking
            .clauses
            .into_iter()
            .flat_map(|clause| clause.into_parts().0)
            .map(|(left, right)| {
                [
                    QfUfTerm::Term(TermRef::Original(dag.node(left).term)),
                    QfUfTerm::Term(TermRef::Original(dag.node(right).term)),
                ]
            })
            .collect();
        assert!(!pairs.is_empty(), "{name}");
        let conflict_pairs = if name == "symmetry-involution" {
            let synthetic: Vec<_> = pairs
                .iter()
                .copied()
                .filter(|pair| {
                    !(0..dag.len() as u32).any(|id| {
                        let args = dag.args(id);
                        if dag.node(id).operator != Operator::Equal || args.len() != 2 {
                            return false;
                        }
                        let original = [args[0], args[1]]
                            .map(|id| QfUfTerm::Term(TermRef::Original(dag.node(id).term)));
                        original == *pair || original == [pair[1], pair[0]]
                    })
                })
                .collect();
            assert!(!synthetic.is_empty(), "{name}: no new equality atom");
            synthetic
        } else {
            pairs
        };
        let mut stats = EngineStats::default();
        let (answer, certificate) = solve_with_certificate(
            &snapshot,
            &control,
            &mut stats,
            CheckingCertificate::new(&snapshot),
        );
        assert!(
            certificate.failure.is_none(),
            "{name}: {:?}",
            certificate.failure
        );
        assert!(stats.symmetry_clauses > 0, "{name}");
        assert_eq!(tests::answer_status(answer), expected, "{name}");
        assert_eq!(
            tests::answer_status(solve(&snapshot, &control, &mut EngineStats::default())),
            expected,
            "{name}"
        );
        let mut no_symmetry_stats = EngineStats::default();
        let (answer, no_symmetry) = solve_with_certificate(
            &snapshot,
            &control,
            &mut no_symmetry_stats,
            CheckingCertificate::with_fault(&snapshot, CertificateFault::SymmetryMissing),
        );
        assert!(
            no_symmetry.failure.is_none(),
            "{name}: {:?}",
            no_symmetry.failure
        );
        assert_eq!(no_symmetry_stats.symmetry_clauses, 0);
        assert_eq!(tests::answer_status(answer), expected, "{name}");
        if expected == "unsat" {
            assert!(
                certificate
                    .transient_theory_payloads()
                    .iter()
                    .any(|(_, payload)| {
                        let TheoryPayload::QfUfOrderedConflict { literals, .. } = payload;
                        literals.iter().any(|node| match node {
                            QfUfNode::Equality(arguments) => conflict_pairs.iter().any(|pair| {
                                *arguments == *pair || *arguments == [pair[1], pair[0]]
                            }),
                            _ => false,
                        })
                    }),
                "{name}: no EUF conflict over an orbit equality"
            );
            let (answer, _) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::with_fault(&snapshot, CertificateFault::EufDroppedEdge),
            );
            assert!(
                matches!(answer, EngineAnswer::CertificateFailure(error) if error.is_rejected())
            );
        }
    }
}

#[test]
fn checked_euf_reflexive_and_swapped_equalities_match_disabled_certificate() {
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-fun f (U U) U)(assert (= a a))(assert (= a b))\
         (assert (= b a))(assert (= (f a b) (f b a)))",
        true,
    );
    assert_checked_answer(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-fun f (U) U)\
         (assert (or (= b a) (= c a)))\
         (assert (distinct (f a) (f b)))(assert (distinct (f a) (f c)))",
        false,
    );
}

#[test]
fn checked_euf_witnesses_follow_repeated_session_scopes() {
    let (mut session, _, _) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
         (declare-const p Bool)(check-sat)",
    );
    for _ in 0..3 {
        session.push(1).unwrap();
        let mut reader = crate::reader::SExprReader::new("euf-scope.smt2");
        reader
            .feed(b"(assert (distinct (f true) (f false) (f p)))")
            .unwrap();
        reader.finish();
        while let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() {
            crate::command::execute(&mut session, form, crate::query::CheckLimits::default())
                .unwrap();
        }
        for expected_sat in [false, true] {
            let prepared = session
                .prepare_controlled_query(&[], crate::query::CheckLimits::default())
                .unwrap();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let (answer, certificate) = solve_with_certificate(
                &snapshot,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::new(&snapshot),
            );
            assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
            if expected_sat {
                assert!(matches!(answer, EngineAnswer::Sat(_)));
            } else {
                assert!(matches!(answer, EngineAnswer::Unsat(_)));
                session.pop(1).unwrap();
            }
        }
    }
}

fn assert_checked_search_sites(
    script: &str,
    expected: SolveResult,
    expected_sites: &[crate::certify::TransientSite],
) -> Vec<crate::certify::TransientSite> {
    let _recording = super::enable_history_recording();
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder =
        Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
            .ok()
            .unwrap();
    encoder.encode(&control).unwrap();
    assert!(!encoder.root_unsat);
    encoder.bind_certificate_nodes();
    let assumptions = encoder.assumption_lits();
    assert_eq!(encoder.solver.solve(&assumptions, &mut || false), expected);
    let certificate = &encoder.solver.certificate;
    assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
    for site in expected_sites {
        assert!(
            certificate.transient_sites().contains(site),
            "missing {site:?}: {:?}",
            certificate.transient_sites()
        );
    }
    certificate.transient_sites().to_vec()
}

#[test]
fn checked_euf_root_explanation_closes_transitive_congruence() {
    let _recording = super::enable_history_recording();
    assert_checked_search_sites(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)\
         (declare-const p Bool)(assert (= a b))(assert (= b c))\
         (assert (or (= (f (g a)) (f (g c))) p))(check-sat)",
        SolveResult::Sat,
        &[crate::certify::TransientSite::RootExplanation],
    );
}

#[test]
fn checked_euf_request_and_terminal_conflicts_close_boolean_congruence() {
    let _recording = super::enable_history_recording();
    let sites = assert_checked_search_sites(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
         (declare-const p Bool)(assert (distinct (f true) (f false) (f p)))(check-sat)",
        SolveResult::Unsat,
        &[
            crate::certify::TransientSite::RequestConflict,
            crate::certify::TransientSite::TerminalConflict,
        ],
    );
    // Each conflict is checked once, at its producer: no selector guard or duplicate changes it.
    assert!(!sites.contains(&crate::certify::TransientSite::TheoryConflict));
}

#[test]
fn checked_euf_cached_explanation_precedes_boolean_conflict_analysis() {
    let _recording = super::enable_history_recording();
    assert_checked_search_sites(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)\
         (define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))\
         (assert (not (and (= (f a) (f c)) (= (g a) (g c)))))\
         (check-sat-assuming (ab bc))",
        SolveResult::Unsat,
        &[crate::certify::TransientSite::CachedExplanation],
    );
}

#[test]
fn checked_euf_assumption_analysis_closes_negative_equality() {
    let _recording = super::enable_history_recording();
    assert_checked_search_sites(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-const q Bool)(assert (= a b))\
         (assert (distinct a c))(assert (= q (= b c)))(check-sat-assuming (q))",
        SolveResult::Unsat,
        &[
            crate::certify::TransientSite::RootExplanation,
            crate::certify::TransientSite::AssumptionAnalysis,
        ],
    );
}

fn assert_euf_assumption_analysis(fault: CertificateFault) {
    use crate::certify::{CertificateError, QfUfOrderedStep, TheoryPayload, TransientSite};

    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-fun f (U) U)\
         (define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))\
         (define-fun fac () Bool (= (f a) (f c)))\
         (check-sat-assuming (ab bc (not fac)))",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate = CheckingCertificate::with_fault(&snapshot, fault);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .ok()
        .unwrap();
    encoder.encode(&control).unwrap();
    assert!(!encoder.root_unsat);
    encoder.bind_certificate_nodes();
    let assumptions = encoder.assumption_lits();
    assert_eq!(assumptions.len(), 3);
    let result = encoder.solver.solve(&assumptions, &mut || false);
    let certificate = &encoder.solver.certificate;
    let payloads: Vec<_> = certificate
        .transient_theory_payloads()
        .iter()
        .filter_map(|(site, payload)| {
            (*site == TransientSite::AssumptionAnalysis).then_some(payload)
        })
        .collect();
    assert_eq!(payloads.len(), 1, "{:?}", certificate.transient_sites());
    let TheoryPayload::QfUfOrderedConflict { literals, steps } = payloads[0];
    assert_eq!(literals.len(), 3);
    assert!(steps
        .iter()
        .any(|step| matches!(step, QfUfOrderedStep::Congruence { .. })));

    match fault {
        CertificateFault::None => {
            assert_eq!(result, SolveResult::Unsat);
            assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
            assert_eq!(encoder.solver.failed_assumptions().len(), assumptions.len());
            for assumption in assumptions {
                assert!(encoder.solver.failed_assumptions().contains(&assumption));
            }
        }
        CertificateFault::EufDroppedEdgeAt(TransientSite::AssumptionAnalysis) => {
            assert_eq!(result, SolveResult::Unknown);
            assert_eq!(
                certificate.failure,
                Some(CertificateOutcome::Rejected(
                    CertificateError::InvalidQfUfWitness
                ))
            );
            assert!(matches!(
                encoder.solver.unknown_reason(),
                Some(crate::engine::sat::SolveUnknown::Certificate(error)) if error.is_rejected()
            ));
            assert!(encoder.solver.failed_assumptions().is_empty());
            assert_eq!(encoder.solver.stats().conflicts, 0);
        }
        _ => panic!("unsupported assumption-analysis fault"),
    }
}

#[test]
fn checked_euf_assumption_analysis_checks_original_witness() {
    let _recording = super::enable_history_recording();
    assert_euf_assumption_analysis(CertificateFault::None);
}

#[test]
fn rejected_euf_assumption_analysis_precedes_failed_assumption_collection() {
    let _recording = super::enable_history_recording();
    assert_euf_assumption_analysis(CertificateFault::EufDroppedEdgeAt(
        crate::certify::TransientSite::AssumptionAnalysis,
    ));
}

#[test]
fn checked_euf_uncached_explanation_precedes_assumption_analysis() {
    let _recording = super::enable_history_recording();
    assert_checked_search_sites(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-fun f (U) U)(declare-const r Bool)\
         (declare-fun h (Bool) U)(declare-const d U)(assert (= (h r) d))\
         (define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))\
         (assert (or (not (= (f a) (f c))) r))\
         (check-sat-assuming (ab bc (not r)))",
        SolveResult::Unsat,
        &[
            crate::certify::TransientSite::UncachedExplanation,
            crate::certify::TransientSite::AssumptionAnalysis,
        ],
    );
}

struct LateAtomEuf {
    euf: crate::engine::euf::Euf,
    left: crate::engine::euf::NodeId,
    right: crate::engine::euf::NodeId,
    target: Var,
    registered: bool,
    false_propagation: bool,
}

impl crate::engine::theory::Theory for LateAtomEuf {
    type IncompleteReason = std::convert::Infallible;

    fn push_level(&mut self) {
        self.euf.push_level();
    }

    fn pop_levels(&mut self, levels: u32) {
        self.euf.pop_levels(levels);
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut crate::engine::theory::TheoryCtx<'_>) {
        self.euf.assert_lits(lits, ctx);
    }

    fn final_check(
        &mut self,
        ctx: &mut crate::engine::theory::TheoryCtx<'_>,
    ) -> crate::engine::theory::FinalCheck<Self::IncompleteReason> {
        if !self.registered {
            self.euf.register_eq(self.target, self.left, self.right);
            self.registered = true;
            if self.false_propagation {
                ctx.propagate(self.target.pos());
            }
        }
        self.euf.final_check(ctx)
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        self.euf.explain(lit, out);
    }

    fn certificate_payload(&self, clause: &[Lit]) -> Option<crate::certify::TheoryPayload> {
        self.euf.certificate_payload(clause)
    }
}

fn assert_late_euf_request_checked(false_propagation: bool) {
    use crate::engine::euf::{Euf, FuncId};
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-const p Bool)(assert (= a b))(assert (= b c))\
         (assert (or (= a c) p))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let ab = dag.assertions[0];
    let bc = dag.assertions[1];
    let ac = dag.args(dag.assertions[2])[0];
    let p = dag.args(dag.assertions[2])[1];
    let term_ids = [dag.args(ab)[0], dag.args(ab)[1], dag.args(bc)[1]];
    let mut euf = Euf::new();
    let mut nodes = Vec::new();
    for (index, id) in term_ids.into_iter().enumerate() {
        let node = euf.app(FuncId(index as u32), &[]);
        euf.bind_certificate_node(
            node,
            crate::certify::QfUfNode::Term(TermRef::Original(dag.node(id).term)),
        );
        nodes.push(node);
    }
    euf.register_eq(Var(0), nodes[0], nodes[1]);
    euf.register_eq(Var(1), nodes[1], nodes[2]);
    let mut certificate = CheckingCertificate::new(&snapshot);
    for (index, id) in [ab, bc, ac, p].into_iter().enumerate() {
        assert!(certificate.atom(
            TermRef::Original(dag.node(id).term),
            Var(index as u32).pos()
        ));
    }
    let theory = LateAtomEuf {
        euf,
        left: nodes[0],
        right: nodes[2],
        target: Var(2),
        registered: false,
        false_propagation,
    };
    let mut solver = Solver::new_with_certificate(theory, certificate);
    for index in 0..4 {
        let var = solver.new_var();
        assert_eq!(var, Var(index));
        solver.set_theory_var(var);
        solver.set_phase(var, false);
    }
    assert!(solver.add_clause(&[Var(0).pos()]));
    assert!(solver.add_clause(&[Var(1).pos()]));
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert_eq!(solver.model_value(Var(2).pos()), LBool::True);
    let certificate = &solver.certificate;
    assert!(certificate.failure.is_none(), "{:?}", certificate.failure);
    let site = if false_propagation {
        crate::certify::TransientSite::FalsePropagation
    } else {
        crate::certify::TransientSite::CallbackLemma
    };
    assert!(
        certificate.transient_sites().contains(&site),
        "{:?}",
        certificate.transient_sites()
    );
    if !false_propagation {
        assert!(solver.stats().theory_lemmas > 0);
        assert!(
            certificate
                .transient_sites()
                .iter()
                .filter(|&&event| event == site)
                .count()
                >= 2
        );
    }
}

#[test]
fn checked_euf_callback_lemma_survives_root_normalization() {
    let _recording = super::enable_history_recording();
    assert_late_euf_request_checked(false);
}

#[test]
fn checked_euf_false_propagation_closes_late_equality() {
    let _recording = super::enable_history_recording();
    assert_late_euf_request_checked(true);
}

#[test]
fn checked_euf_minimized_request_conflict_closes_original_clause() {
    assert_checked_search_sites(
        include_str!("euf-request-min.smt2"),
        SolveResult::Sat,
        &[crate::certify::TransientSite::RequestConflict],
    );
}

#[test]
fn checked_euf_minimized_cached_explanation_closes_original_clause() {
    assert_checked_search_sites(
        include_str!("euf-cached-min.smt2"),
        SolveResult::Sat,
        &[crate::certify::TransientSite::CachedExplanation],
    );
}

#[test]
fn checked_euf_nested_folded_ite_boolean_arguments() {
    for inner in [
        "(ite true (g (p a)) (g (p b)))",
        "(ite false (g (p b)) (g (p a)))",
        "(ite (not false) (g (p a)) (g (p b)))",
        "(ite (p b) (g (p a)) (g (p a)))",
    ] {
        let script = format!(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
             (declare-fun p (U) Bool)(declare-fun g (Bool) U)\
             (assert (= a b))\
             (assert (distinct (ite (p a) {inner} (g (p a))) (g (p b))))(check-sat)"
        );
        let (_session, snapshot, control) = prepared_script(&script);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut disabled = Encoder::new(&snapshot, &dag);
        let mut checked =
            Encoder::new_with_certificate(&snapshot, &dag, CheckingCertificate::new(&snapshot))
                .ok()
                .unwrap();
        disabled.encode(&control).unwrap();
        checked.encode(&control).unwrap();
        assert_eq!(disabled.submitted_clauses, checked.submitted_clauses);
        assert_eq!(disabled.lits, checked.lits);
        assert_eq!(disabled.solver.num_vars(), checked.solver.num_vars());
        assert_nested_ite_answer::<sat::certificate::NoLrat>(&snapshot, &control, false, inner);
        assert_nested_ite_answer::<sat::certificate::ProofIds>(&snapshot, &control, false, inner);
    }
}

#[test]
fn checked_euf_nested_folded_ite_survives_pop() {
    let mut session = crate::session::Session::new();
    let sort = session.declare_sort("U").unwrap();
    let bool_sort = session.bool_sort();
    let a_decl = session.declare("a", &[], sort).unwrap();
    let b_decl = session.declare("b", &[], sort).unwrap();
    let p = session.declare("p", &[sort], bool_sort).unwrap();
    let g = session.declare("g", &[bool_sort], sort).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let pa = session.apply(p, &[a]).unwrap();
    let pb = session.apply(p, &[b]).unwrap();
    let ga = session.apply(g, &[pa]).unwrap();
    let gb = session.apply(g, &[pb]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let inner = session.construct(Operator::Ite, &[truth, ga, gb]).unwrap();
    let outer = session.construct(Operator::Ite, &[pa, inner, ga]).unwrap();
    let eq = session.construct(Operator::Equal, &[a, b]).unwrap();
    session.assert(eq, None).unwrap();
    for _ in 0..2 {
        for (left, right) in [(pa, pb), (outer, gb)] {
            session.push(1).unwrap();
            let bad = session
                .construct(Operator::Distinct, &[left, right])
                .unwrap();
            session.assert(bad, None).unwrap();
            for expected_sat in [false, true] {
                let prepared = session
                    .prepare_controlled_query(&[], crate::query::CheckLimits::default())
                    .unwrap();
                let (snapshot, control) = prepared.into_ready().unwrap();
                assert_nested_ite_answer::<sat::certificate::NoLrat>(
                    &snapshot,
                    &control,
                    expected_sat,
                    "pop",
                );
                assert_nested_ite_answer::<sat::certificate::ProofIds>(
                    &snapshot,
                    &control,
                    expected_sat,
                    "pop",
                );
                if !expected_sat {
                    session.pop(1).unwrap();
                }
            }
        }
    }
}

fn assert_nested_ite_answer<P: sat::certificate::ProofPolicy>(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    expected_sat: bool,
    case: &str,
) {
    let level = if P::ENABLED {
        UnsatEvidenceLevel::Full
    } else {
        UnsatEvidenceLevel::Lemma
    };
    let (answer, certificate) = solve_with_certificate(
        snapshot,
        control,
        &mut EngineStats::default(),
        CheckingCertificate::<P>::with_level(snapshot, level),
    );
    assert!(
        certificate.failure.is_none(),
        "{case}: {:?}",
        certificate.failure
    );
    assert_eq!(
        matches!(answer, EngineAnswer::Sat(_)),
        expected_sat,
        "{case}"
    );
    assert_eq!(
        matches!(answer, EngineAnswer::Unsat(_)),
        !expected_sat,
        "{case}"
    );
    if !expected_sat {
        assert_eq!(certificate.checker.certified_level(), Some(level), "{case}");
    }
}
