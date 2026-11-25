use super::super::super::replay::ReplayBindings;
use super::super::super::structural_capture::{
    CapturedTerm, IntroductionRecipe, StructuralCapture,
};
use super::*;
use crate::engine::retained::ReplayIncompatibility;

#[test]
fn replay_preserves_sparse_reverse_physical_atoms_and_signed_aliases() {
    let (_session, snapshot, p, _, _) = sat_translation_fixture();
    let q = TermRef::Original(snapshot.assertions()[0].term);
    let control = CheckControl::new(&CheckLimits::default());
    let (solver, transaction, _) = retained_bridge_fixture(&snapshot, &control);
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.bind_current_map(view).unwrap();
    let mut bindings = ReplayBindings::default();
    for (index, variable, term) in [(4, Var(18), p), (11, Var(17), q)] {
        let TermRef::Original(term) = term else {
            panic!("original atom");
        };
        let recipe = IntroductionRecipe::Atom {
            variable,
            term: CapturedTerm::Original(snapshot.ir_id(term).unwrap()),
        };
        let prepared = bindings
            .prepare(&recipe, &snapshot, &mut certificate.builder)
            .expect("physical atom rebuild");
        assert!(
            matches!(prepared.step.rule, CertificateRule::SatAtom { variable: actual, .. } if actual == variable.0)
        );
        let accepted = certificate
            .submit(prepared.step.clone())
            .expect("dense atom accepted");
        assert_eq!(
            certificate.schedule_current_variable(variable),
            Ok(if index == 4 { 0 } else { 1 })
        );
        prepared.commit(index, accepted, &mut bindings);
    }
    let TermRef::Original(p) = p else {
        unreachable!()
    };
    let recipe = IntroductionRecipe::Term {
        sort: snapshot.bool_sort(),
        operator: Operator::Not,
        arguments: Box::new([CapturedTerm::Original(snapshot.ir_id(p).unwrap())]),
    };
    let prepared = bindings
        .prepare(&recipe, &snapshot, &mut certificate.builder)
        .expect("fresh signed alias term");
    let accepted = certificate.submit(prepared.step.clone()).unwrap();
    prepared.commit(29, accepted, &mut bindings);
    let recipe = IntroductionRecipe::Alias {
        term: CapturedTerm::Derived(29),
        literal: Var(18).neg(),
    };
    let prepared = bindings
        .prepare(&recipe, &snapshot, &mut certificate.builder)
        .expect("signed alias rebuild");
    assert!(
        matches!(prepared.step.rule, CertificateRule::SatLiteralAlias { literal, .. } if literal == SatLiteral::from(Var(18).neg()))
    );
    assert!(certificate.submit(prepared.step).is_some());
    assert_eq!(
        certificate.project_literal(Var(18).neg().into()).unwrap(),
        Some(SatLiteral {
            variable: 0,
            positive: false
        })
    );
    assert_eq!(solver.num_vars(), 19);
    assert!(certificate.ready_for_search());
}

#[test]
fn replay_requires_committed_derived_terms_and_current_originals() {
    let (mut session, snapshot, _control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(check-sat)");
    let (next, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut certificate = CheckingCertificate::new(&next);
    let mut bindings = ReplayBindings::default();
    let recipe = IntroductionRecipe::Term {
        sort: next.bool_sort(),
        operator: Operator::BoolConst(true),
        arguments: Box::new([]),
    };
    let prepared = bindings
        .prepare(&recipe, &next, &mut certificate.builder)
        .unwrap();
    let accepted = certificate.submit(prepared.step.clone()).unwrap();
    prepared.commit(3, accepted, &mut bindings);
    let before = certificate.checker.emitted_step_count();
    let recipes = [
        IntroductionRecipe::Atom {
            variable: Var(17),
            term: CapturedTerm::Derived(5),
        },
        IntroductionRecipe::Atom {
            variable: Var(17),
            term: CapturedTerm::Original(snapshot.ir_id(snapshot.assertions()[0].term).unwrap()),
        },
    ];
    for recipe in recipes {
        assert!(matches!(
            bindings.prepare(&recipe, &next, &mut certificate.builder),
            Err(ReplayIncompatibility::MissingRecipe)
        ));
        assert_eq!(certificate.checker.emitted_step_count(), before);
    }
}

#[test]
fn replay_missing_bindings_never_substitute_another_committed_record() {
    use super::super::super::structural_capture::CapturedAssumption;
    let (_session, snapshot, p, _, _) = sat_translation_fixture();
    let mut certificate = CheckingCertificate::new(&snapshot);
    let mut bindings = ReplayBindings::default();
    for (index, recipe) in [
        (
            3,
            IntroductionRecipe::Term {
                sort: snapshot.bool_sort(),
                operator: Operator::BoolConst(true),
                arguments: Box::new([]),
            },
        ),
        (
            7,
            IntroductionRecipe::Scope {
                support: Box::new([]),
                assumptions: Box::new([]),
            },
        ),
    ] {
        let prepared = bindings
            .prepare(&recipe, &snapshot, &mut certificate.builder)
            .unwrap();
        let accepted = certificate.submit(prepared.step.clone()).unwrap();
        prepared.commit(index, accepted, &mut bindings);
    }
    let TermRef::Original(p) = p else {
        unreachable!()
    };
    let original = CapturedTerm::Original(snapshot.ir_id(p).unwrap());
    let before = certificate.checker.emitted_step_count();
    for recipe in [
        IntroductionRecipe::Atom {
            variable: Var(17),
            term: CapturedTerm::Derived(19),
        },
        IntroductionRecipe::TrustedLearned {
            clause: Box::new([]),
            scope: Some(19),
        },
        IntroductionRecipe::Conjunct {
            premise: 19,
            path: Box::new([]),
            term: original,
        },
    ] {
        assert!(matches!(
            bindings.prepare(&recipe, &snapshot, &mut certificate.builder),
            Err(ReplayIncompatibility::MissingRecipe)
        ));
    }
    let recipe = IntroductionRecipe::Scope {
        support: Box::new([]),
        assumptions: Box::new([CapturedAssumption {
            ordinal: 0,
            term: CapturedTerm::Derived(3),
            atom: original,
            negated: false,
        }]),
    };
    assert!(matches!(
        bindings.prepare(&recipe, &snapshot, &mut certificate.builder),
        Err(ReplayIncompatibility::InvalidRecipe)
    ));
    let recipe = IntroductionRecipe::Root {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        clauses: Box::new([]),
        lowered: false,
    };
    assert!(matches!(
        bindings.prepare(&recipe, &snapshot, &mut certificate.builder),
        Err(ReplayIncompatibility::InvalidRecipe)
    ));
    assert_eq!(certificate.checker.emitted_step_count(), before);
}

#[test]
fn replay_rebuilds_disposed_capture_through_real_clause_submissions() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    let original = encoder.solver.certificate.checker.emitted_step_count();
    let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
    capture.discard_fresh_index_for_test();
    encoder.solver.certificate.sat_terms.fill(None);
    encoder.solver.certificate.equality_lits.clear();
    drop(encoder);
    let summary = super::rebuild_owned_introductions_summary(&snapshot, &capture);
    assert_eq!(
        summary.len, original as usize,
        "accepted step count equals the original certificate's emitted steps"
    );
    assert_eq!(
        summary.emitted,
        original + 1,
        "rebuilt step count differs only by the namespace-shift term"
    );
    assert!(summary.clauses.len() > 1);
}

#[test]
fn replay_orbit_continuation_requires_its_committed_block() {
    let mut refused = 0;
    for &(_, body, _) in cases::SYMMETRY_CASES {
        let (_session, snapshot, control) =
            prepared_script(&format!("(set-logic QF_UF){body}(check-sat)"));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
            &snapshot, &control, &dag,
        );
        encoder.encode(&control).unwrap();
        assert!(encoder.assert_symmetry_breaking() > 0);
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
        let capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
        drop(encoder);
        let mut certificate = CheckingCertificate::new(&snapshot);
        certificate.bind_current_map(view).unwrap();
        let mut bindings = ReplayBindings::default();
        for (index, recipe) in capture.introductions().iter().enumerate() {
            if matches!(recipe, IntroductionRecipe::Orbit(witness) if witness.position > 0) {
                assert!(matches!(
                    bindings.prepare(recipe, &snapshot, &mut certificate.builder),
                    Err(ReplayIncompatibility::MissingRecipe)
                ));
                refused += 1;
                break;
            }
            let prepared = bindings
                .prepare(recipe, &snapshot, &mut certificate.builder)
                .unwrap();
            let accepted = certificate.submit(prepared.step.clone()).unwrap();
            if !matches!(recipe, IntroductionRecipe::Orbit(_)) {
                prepared.commit(index, accepted, &mut bindings);
            }
        }
    }
    assert!(refused > 0);
}

#[cfg(feature = "proofs")]
#[test]
fn replay_resolves_source_only_originals_outside_the_query_prefix() {
    let (_session, snapshot, _) =
        prepared_script("(set-logic QF_UF)(assert (let ((unused false)) true))(check-sat)");
    let table = snapshot.term_table();
    assert!(table.len() > table.query_len());
    let original = table.node(table.query_len() as u32).term;
    let id = snapshot.ir_id(original).unwrap();
    assert_eq!(snapshot.ir_query_index(id), None);
    let mut certificate = CheckingCertificate::new(&snapshot);
    let bindings = ReplayBindings::default();
    let recipe = IntroductionRecipe::Term {
        sort: snapshot.bool_sort(),
        operator: Operator::Not,
        arguments: Box::new([CapturedTerm::Original(id)]),
    };
    let prepared = bindings
        .prepare(&recipe, &snapshot, &mut certificate.builder)
        .unwrap();
    assert!(
        matches!(&prepared.step.rule, CertificateRule::FreshTerm { arguments, .. }
        if arguments.as_ref() == [TermRef::Original(original)])
    );
    assert!(certificate.submit(prepared.step).is_some());
}

/// Runs the first check of the script under its `(push 1)` and takes the
/// capture the check recorded, leaving the session ready for the second
/// check the caller appends.
fn pushed_capture(
    script: &str,
    eq_learn: bool,
    solve: bool,
) -> (Session, QuerySnapshot, StructuralCapture) {
    let (session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    if solve {
        let (answer, mut sink) = solve_with_encoder(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            encoder,
            &mut Instant::now(),
        );
        assert!(
            matches!(answer, EngineAnswer::Unsat(_)),
            "{:?}",
            sink.failure
        );
        let mut capture = std::mem::take(&mut sink.structural_capture);
        capture.discard_fresh_index_for_test();
        sink.sat_terms.fill(None);
        sink.equality_lits.clear();
        drop(sink);
        (session, snapshot, capture)
    } else {
        encoder.encode(&control).unwrap();
        if eq_learn {
            encoder.assert_implied_equalities().unwrap();
        }
        let mut capture = std::mem::take(&mut encoder.solver.certificate.structural_capture);
        capture.discard_fresh_index_for_test();
        encoder.solver.certificate.sat_terms.fill(None);
        encoder.solver.certificate.equality_lits.clear();
        drop(encoder);
        (session, snapshot, capture)
    }
}

/// The fresh rebuild stream, the observed scope values, and the accepted
/// handle for each replayed record.
struct ScopedRebuild<'a> {
    rebuilt: CheckingCertificate<'a>,
    observations: Vec<(usize, ScopeId, ScopeId)>,
    handles: FxHashMap<usize, AcceptedStepId>,
}

/// Replays every owned record on a fresh Lemma stream with the current map
/// bound to the sink and, for each scope-reading record, reports the record
/// index, the scope the stream committed for the record's scope reference,
/// and the scope in the rule submitted. `skip_final` leaves the capture's
/// final conflict unplayed so the stream stays open. `adjust` sees every rule
/// before submit; the map remap runs inside submit and rewrites only the
/// clause and literal variables, never the scope a rule carries.
fn scoped_rebuild_records<'a>(
    snapshot: &'a QuerySnapshot,
    capture: &StructuralCapture,
    skip_final: bool,
    adjust: impl FnMut(usize, &IntroductionRecipe, &mut CertificateRule),
) -> ScopedRebuild<'a> {
    let mut rebuilt = CheckingCertificate::<super::super::sat::certificate::NoLrat>::with_level(
        snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    let mut storage = Solver::new(crate::engine::theory::NoTheory);
    let limit = capture
        .introductions()
        .iter()
        .filter_map(|recipe| match recipe {
            IntroductionRecipe::Atom { variable, .. } => Some(variable.0),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    while storage.num_vars() <= limit {
        storage.new_var();
    }
    let transaction = storage
        .initialize_empty_retained_for_test(snapshot)
        .unwrap();
    let view = storage
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    let map = super::super::CurrentCertificateMap::new(view);
    rebuilt.replay_stream = Some(map.stream().clone());
    rebuilt.current_map = Some(map);
    assert!(rebuilt
        .fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(false),
            Box::new([])
        )
        .is_some());
    let mut bindings = ReplayBindings::default();
    let mut committed = FxHashMap::default();
    let mut observed = Vec::new();
    let mut handles = FxHashMap::default();
    let mut adjust = adjust;
    for (index, recipe) in capture.introductions().iter().enumerate() {
        if skip_final && matches!(recipe, IntroductionRecipe::Final { .. }) {
            continue;
        }
        let prepared = bindings
            .prepare(recipe, snapshot, &mut rebuilt.builder)
            .expect("owned record rebuild");
        let mut step = prepared.step.clone();
        let reference = match recipe {
            IntroductionRecipe::Rewrite { scope, .. }
            | IntroductionRecipe::TermIte { scope, .. }
            | IntroductionRecipe::Proxy { scope, .. }
            | IntroductionRecipe::ImpliedEquality { scope, .. }
            | IntroductionRecipe::Definition { scope, .. }
            | IntroductionRecipe::DefaultEncoding { scope, .. } => Some(*scope),
            IntroductionRecipe::TrustedLearned { scope, .. } => *scope,
            IntroductionRecipe::Theory(witness) => witness.scope,
            _ => None,
        };
        adjust(index, recipe, &mut step.rule);
        let submitted = match &step.rule {
            CertificateRule::Rewrite { scope, .. }
            | CertificateRule::SatTermIte { scope, .. }
            | CertificateRule::SatProxy { scope, .. }
            | CertificateRule::SatImpliedEquality { scope, .. }
            | CertificateRule::SatDefinition { scope, .. }
            | CertificateRule::SatDefaultEncoding { scope, .. }
            | CertificateRule::TheoryLemma { scope, .. }
            | CertificateRule::TrustedLearnedClause { scope, .. } => Some(*scope),
            _ => None,
        };
        if let CertificateRule::GuardedScope { id, .. } = &step.rule {
            committed.insert(index, *id);
        }
        if let (Some(reference), Some(submitted)) = (reference, submitted) {
            observed.push((index, committed[&reference], submitted));
        }
        let handle = rebuilt
            .submit(step)
            .unwrap_or_else(|| panic!("rebuilt {index}: {:?}", rebuilt.failure));
        handles.insert(index, handle);
        prepared.commit(index, handle, &mut bindings);
        assert!(rebuilt.ready_for_search());
    }
    ScopedRebuild {
        rebuilt,
        observations: observed,
        handles,
    }
}

fn assert_pushed_scope_observed(observations: Vec<(usize, ScopeId, ScopeId)>, pushed: usize) {
    let (_index, committed, submitted) = observations
        .into_iter()
        .find(|(index, _, _)| *index == pushed)
        .unwrap_or_else(|| panic!("the rebuild submits a scoped rule"));
    assert_eq!(
        submitted, committed,
        "the rebuilt rule carries the scope the stream committed for the record's scope reference"
    );
    assert_ne!(
        submitted,
        ScopeId::FULL,
        "the pushed scope is distinct from the full scope"
    );
}

#[test]
fn replay_definition_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat)",
        false,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::Definition { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real Definition captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_default_encoding_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert (xor (not p) q r))(check-sat)",
        false,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::DefaultEncoding { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real DefaultEncoding captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_rewrite_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert (not (not p)))(check-sat)",
        false,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::Rewrite { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real Rewrite captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_term_ite_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(push 1)(assert (= (ite p a b) (f (not q))))(check-sat)",
        false,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::TermIte { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real TermIte captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_proxy_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(push 1)(assert (= (ite p a b) (f (not q))))(check-sat)",
        false,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::Proxy { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real Proxy captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_implied_equality_rebuild_submits_the_scope_the_stream_committed() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat)",
        true,
        false,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| {
            matches!(
                record,
                IntroductionRecipe::ImpliedEquality { scope, .. }
                    if matches!(records[*scope], IntroductionRecipe::Scope { .. })
            )
        })
        .unwrap_or_else(|| panic!("a real ImpliedEquality captured under the pushed scope"));
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_theory_rebuild_submits_the_scope_the_stream_committed() {
    // The record is a real capture whose scope reference was repointed at the
    // pushed scope record: the real stream submits theory lemmas at the full
    // scope, so no real capture carries a scoped Theory record.
    let (mut session, snapshot, mut capture) = pushed_capture(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(push 1)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)",
        false,
        true,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .position(|record| matches!(record, IntroductionRecipe::Theory(witness) if witness.scope.is_none()))
        .unwrap_or_else(|| panic!("a real Theory lemma captured under the pushed scope"));
    assert!(
        matches!(records[0], IntroductionRecipe::Scope { .. }),
        "the pushed scope record"
    );
    match &mut capture.introductions_mut_for_test()[pushed] {
        IntroductionRecipe::Theory(witness) => witness.scope = Some(0),
        _ => unreachable!(),
    }
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_trusted_learned_rebuild_submits_the_scope_the_stream_committed() {
    // The record is a real capture whose scope reference was repointed at the
    // pushed scope record: the real stream submits learned clauses at the full
    // scope, so no real capture carries a scoped TrustedLearned record.
    let (mut session, snapshot, mut capture) = pushed_capture(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
        false,
        true,
    );
    let records = capture.introductions();
    let pushed = records
        .iter()
        .rposition(|record| matches!(record, IntroductionRecipe::TrustedLearned { clause, .. } if clause.is_empty()))
        .unwrap_or_else(|| panic!("the real search closes with an empty learned clause"));
    assert!(
        matches!(
            records[pushed],
            IntroductionRecipe::TrustedLearned { scope: None, .. }
        ),
        "the real stream submits the learned clause at the full scope"
    );
    assert!(
        matches!(records[0], IntroductionRecipe::Scope { .. }),
        "the pushed scope record"
    );
    match &mut capture.introductions_mut_for_test()[pushed] {
        IntroductionRecipe::TrustedLearned { scope, .. } => *scope = Some(0),
        _ => unreachable!(),
    }
    let result = scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {});
    assert_pushed_scope_observed(result.observations, pushed);
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn replay_final_conflict_accepts_learned_clause_recorded_at_full_or_at_the_committed_scope() {
    // The record is a real capture whose scope reference was repointed at the
    // pushed scope record: the real stream submits the learned clause at the
    // full scope, so the test submits it both at the full scope and at the
    // scope the stream committed.
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert (=> p q r))(assert p)(assert q)(assert (not r))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    let (answer, mut sink) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    assert!(
        matches!(answer, EngineAnswer::Unsat(_)),
        "{:?}",
        sink.failure
    );
    let mut capture = std::mem::take(&mut sink.structural_capture);
    capture.discard_fresh_index_for_test();
    sink.sat_terms.fill(None);
    sink.equality_lits.clear();
    drop(sink);
    let records = capture.introductions();
    let learned = records
        .iter()
        .rposition(|record| matches!(record, IntroductionRecipe::TrustedLearned { clause, .. } if clause.is_empty()))
        .unwrap_or_else(|| panic!("the real search closes with an empty learned clause"));
    assert!(
        matches!(
            records[learned],
            IntroductionRecipe::TrustedLearned { scope: None, .. }
        ),
        "the real stream submits the learned clause at the full scope"
    );
    assert!(
        matches!(records.last(), Some(IntroductionRecipe::Final { premise, .. }) if *premise == learned),
        "the final conflict rests on the learned clause"
    );
    match &mut capture.introductions_mut_for_test()[learned] {
        IntroductionRecipe::TrustedLearned { scope, .. } => *scope = Some(0),
        _ => unreachable!(),
    }
    // Submitted at the full scope, the value a builder that ignores the
    // record's scope reference would submit.
    let mut result_full = scoped_rebuild_records(&snapshot, &capture, true, |index, _, rule| {
        if index == learned {
            if let CertificateRule::TrustedLearnedClause { scope, .. } = rule {
                *scope = ScopeId::FULL;
            }
        }
    });
    let (_index, committed_full, submitted_full) = result_full
        .observations
        .into_iter()
        .find(|(index, _, _)| *index == learned)
        .unwrap_or_else(|| panic!("the TrustedLearned rebuild submits a scoped rule"));
    assert_eq!(
        submitted_full,
        ScopeId::FULL,
        "the clause is recorded at the full scope"
    );
    assert_ne!(
        committed_full,
        ScopeId::FULL,
        "the stream committed the pushed scope for the record's scope reference"
    );
    let probe = result_full
        .rebuilt
        .builder
        .step(CertificateRule::FinalConflict {
            premise: result_full.handles[&learned],
            requested: UnsatEvidenceLevel::Lemma,
        });
    assert!(
        result_full.rebuilt.submit(probe).is_some(),
        "the checker accepts the final conflict built on the clause recorded at the full scope"
    );
    // Submitted at the scope the stream committed for the record's scope reference.
    let mut result = scoped_rebuild_records(&snapshot, &capture, true, |_, _, _| {});
    let (_index, committed, submitted) = result
        .observations
        .into_iter()
        .find(|(index, _, _)| *index == learned)
        .unwrap_or_else(|| panic!("the TrustedLearned rebuild submits a scoped rule"));
    assert_eq!(
        submitted, committed,
        "the rebuilt rule carries the scope the stream committed for the record's scope reference"
    );
    let probe = result.rebuilt.builder.step(CertificateRule::FinalConflict {
        premise: result.handles[&learned],
        requested: UnsatEvidenceLevel::Lemma,
    });
    assert!(
        result.rebuilt.submit(probe).is_some(),
        "the checker also accepts the final conflict built on the clause recorded at the committed scope, so the final-conflict check does not distinguish the two scope values"
    );
    let (next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(
        next.assertions().is_empty(),
        "the push scope's assertions are gone after the pop"
    );
}
#[test]
fn replay_two_scoped_records_resolve_to_their_own_committed_scopes() {
    let (mut session, snapshot, capture) = pushed_capture(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat)",
        true,
        false,
    );
    let records = capture.introductions();
    let scope_records: Vec<usize> = (0..records.len())
        .filter(|index| matches!(records[*index], IntroductionRecipe::Scope { .. }))
        .collect();
    assert_eq!(
        scope_records.len(),
        2,
        "the capture commits a scope for each context"
    );
    let (first, second) = (scope_records[0], scope_records[1]);
    let under_first = records
        .iter()
        .position(|record| {
            matches!(record, IntroductionRecipe::Definition { scope, .. } if *scope == first)
        })
        .unwrap_or_else(|| panic!("a real record under the first committed scope"));
    let under_second = records
        .iter()
        .position(|record| {
            matches!(record, IntroductionRecipe::ImpliedEquality { scope, .. } if *scope == second)
        })
        .unwrap_or_else(|| panic!("a real record under the second committed scope"));
    let observations =
        scoped_rebuild_records(&snapshot, &capture, false, |_, _, _| {}).observations;
    let (_, committed_first, submitted_first) = observations
        .iter()
        .find(|(index, _, _)| *index == under_first)
        .unwrap_or_else(|| panic!("the first-scope record is observed"));
    let (_, committed_second, submitted_second) = observations
        .iter()
        .find(|(index, _, _)| *index == under_second)
        .unwrap_or_else(|| panic!("the second-scope record is observed"));
    assert_ne!(
        committed_first, committed_second,
        "the two committed scopes are distinct"
    );
    assert_ne!(
        *submitted_first,
        ScopeId::FULL,
        "the first record carries a pushed scope"
    );
    assert_ne!(
        *submitted_second,
        ScopeId::FULL,
        "the second record carries a pushed scope"
    );
    assert_eq!(
        *submitted_first, *committed_first,
        "the first record carries the scope the stream committed for its scope reference"
    );
    assert_eq!(
        *submitted_second, *committed_second,
        "the second record carries the scope the stream committed for its scope reference"
    );
    let (_next, _next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
}

#[test]
fn prepared_replay_splitting_moves_the_certificate_payload() {
    let (_session, snapshot, p, _, _) = sat_translation_fixture();
    let TermRef::Original(p) = p else {
        unreachable!()
    };
    let mut bindings = ReplayBindings::default();
    let mut certificate = CheckingCertificate::new(&snapshot);
    let recipe = IntroductionRecipe::Term {
        sort: snapshot.bool_sort(),
        operator: Operator::Not,
        arguments: Box::new([CapturedTerm::Original(snapshot.ir_id(p).unwrap())]),
    };
    let prepared = bindings
        .prepare(&recipe, &snapshot, &mut certificate.builder)
        .unwrap();
    let CertificateRule::FreshTerm { arguments, .. } = &prepared.step.rule else {
        panic!("fresh term");
    };
    let address = arguments.as_ptr();
    let (step, commit) = prepared.into_parts();
    let CertificateRule::FreshTerm { id, arguments, .. } = &step.rule else {
        panic!("fresh term");
    };
    assert_eq!(arguments.as_ptr(), address);
    let term = TermRef::Fresh(*id);
    let accepted = certificate.submit(step).unwrap();
    commit.commit(7, accepted, &mut bindings);
    assert!(matches!(
        bindings
            .prepare(
                &IntroductionRecipe::Atom {
                    variable: Var(17),
                    term: CapturedTerm::Derived(7),
                },
                &snapshot,
                &mut certificate.builder,
            )
            .unwrap()
            .step
            .rule,
        CertificateRule::SatAtom { variable: 17, term: actual } if actual == term
    ));
}
