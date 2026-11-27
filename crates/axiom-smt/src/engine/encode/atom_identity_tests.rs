use super::super::retained_continuation::{complete_append, continue_checked};
use super::*;

fn identity_buffers(sink: &RetainedCheckingCertificate<'_>) {
    let counts = [
        sink.raw_emissions.len(),
        sink.consumed.len(),
        sink.sources.len(),
        sink.rewrite_ids.len(),
        sink.aliases.len(),
        sink.definition_trace.len(),
        sink.transient_sites.len(),
        sink.transient_raw.len(),
        sink.transient_theory_payloads.len(),
    ];
    eprintln!(
        "identity buffers recording={} counts={counts:?}",
        sink.record_history.is_on()
    );
    assert!(!sink.record_history.is_on());
    assert_eq!(counts, [0; 9]);
}

fn identity_sink<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> RetainedCheckingCertificate<'a> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    sink
}

fn identity_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut solver =
        Solver::new_with_certificate(TheoryHub::new_uf_only(), identity_sink(snapshot, control));
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    encoder.encode(control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(!encoder.solver.certificate.failed());
    identity_buffers(&encoder.solver.certificate);
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            let a = dag.ir_id(value.terms.0);
            let b = dag.ir_id(value.terms.1);
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: if a < b { (a, b) } else { (b, a) },
                },
            )
        })
        .collect();
    owner
}

fn identity_answer(
    snapshot: &QuerySnapshot,
    answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
) {
    match answer {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(snapshot, candidate);
        }
        _ => panic!("expected checked SAT"),
    }
}

fn identity_append(first_script: &str, suffix: &str) {
    let (mut session, first, control) = prepared_script(first_script);
    identity_answer(
        &first,
        solve_checked(&first, &control, &mut EngineStats::default()).0,
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = identity_owner(&first, &control, &dag);
    let before: Vec<_> = owner.solver.theory().atom_bindings().collect();
    assert!(!before.is_empty());
    for &(_, lit) in &before {
        assert!(owner.solver.is_frozen(lit.var()));
    }
    let retired = continue_checked(owner, identity_sink(&first, &control), &first, &control)
        .unwrap_or_else(|_| panic!("initial continuation refused"));
    let (second, _) = append_prepared(&mut session, suffix);
    let retired = continue_checked(
        retired.into_owner(),
        identity_sink(&second, &control),
        &second,
        &control,
    )
    .unwrap_or_else(|_| panic!("append continuation refused"));
    let completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    identity_answer(&second, completed.answer);
    identity_answer(
        &second,
        solve_checked(&second, &control, &mut EngineStats::default()).0,
    );
    let owner = completed.retired.owner();
    identity_buffers(&owner.solver.certificate);
    for (atom, lit) in before {
        assert_eq!(owner.solver.theory().atom_lit(atom), Some(lit));
        assert!(owner.solver.is_frozen(lit.var()));
    }
}

#[test]
fn checked_append_reuses_nullary_boolean_binding() {
    identity_append("(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (=> p true))(check-sat)", "(assert q)(check-sat)");
}

#[test]
fn checked_append_introduces_unbound_nullary_boolean() {
    identity_append(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat)",
        "(assert q)(check-sat)",
    );
}

#[test]
fn checked_append_preserves_boolean_application_binding() {
    identity_append("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-fun p (U) Bool)(declare-const q Bool)(assert (or (p a) q))(check-sat)", "(assert (p a))(check-sat)");
}

#[test]
fn checked_append_preserves_equality_binding() {
    identity_append("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const q Bool)(assert (or (= a b) q))(check-sat)", "(assert (= a b))(check-sat)");
}

#[test]
fn checked_append_preserves_negative_boolean_proxy_binding() {
    identity_append("(set-logic QF_UF)(declare-const p Bool)(declare-fun f (Bool) Bool)(declare-fun g (Bool) Bool)(assert (f (not p)))(check-sat)", "(assert (g (not p)))(check-sat)");
}

#[test]
fn checked_append_preserves_compound_boolean_proxy_binding() {
    identity_append("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(declare-fun g (Bool) Bool)(assert (f (or p q)))(check-sat)", "(assert (g (or p q)))(check-sat)");
}

#[test]
fn unchecked_append_preserves_equality_binding() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const q Bool)(assert (or (= a b) q))(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    retained_driver_model(&first, candidate.unwrap());
    let before: Vec<_> = owner.solver.theory().atom_bindings().collect();
    let (second, _) = append_prepared(&mut session, "(assert (= a b))(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&second, &control, owner);
    retained_driver_model(&second, candidate.unwrap());
    for (atom, lit) in before {
        assert_eq!(owner.solver.theory().atom_lit(atom), Some(lit));
    }
}
