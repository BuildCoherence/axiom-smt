use super::*;

fn session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfAx,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

fn constant(session: &mut Session, name: &str, sort: Sort) -> Term {
    let declaration = session.declare(name, &[], sort).unwrap();
    session.apply(declaration, &[]).unwrap()
}

fn fixture() -> (Session, Term, Term, Term, Term) {
    let mut s = session();
    let i_sort = s.declare_sort("I").unwrap();
    let e_sort = s.declare_sort("E").unwrap();
    let a_sort = s.declare_array_sort(i_sort, e_sort).unwrap();
    let a = constant(&mut s, "a", a_sort);
    let b = constant(&mut s, "b", a_sort);
    let i = constant(&mut s, "i", i_sort);
    let e = constant(&mut s, "e", e_sort);
    (s, a, b, i, e)
}

#[test]
fn array_session_read_over_write_is_checked_unsat_in_every_build() {
    let (mut s, a, _, i, e) = fixture();
    let stored = s.store(a, i, e).unwrap();
    let selected = s.select(stored, i).unwrap();
    let different = s.construct(Operator::Distinct, &[selected, e]).unwrap();
    s.assert(different, None).unwrap();
    assert_eq!(s.check(&[], CheckLimits::default()), Ok(CheckStatus::Unsat));
    assert!(matches!(
        s.current_result.as_ref().unwrap().kind,
        ResultKind::CertifiedUnsat(_, _)
    ));
    assert!(s.array_state.trace.matched && s.array_state.trace.certified);
    assert_eq!(
        s.array_state.trace.matched_counts,
        s.array_state.trace.lemmas
    );
}

#[test]
fn array_session_sat_retains_only_the_independently_accepted_array_model() {
    let (mut s, a, _, i, e) = fixture();
    let read = s.select(a, i).unwrap();
    let eq = s.construct(Operator::Equal, &[read, e]).unwrap();
    s.assert(eq, None).unwrap();
    assert_eq!(s.check(&[], CheckLimits::default()), Ok(CheckStatus::Sat));
    assert!(s.array_state.trace.evaluated);
    let handle = s.current_model_handle().unwrap();
    assert!(s
        .serialize_model(handle)
        .unwrap()
        .contains("(as const (Array |I| |E|))"));
    let value = s.get_value(handle, a).unwrap();
    assert!(s
        .serialize_value(handle, value)
        .unwrap()
        .contains("(as const (Array |I| |E|))"));
}

#[test]
fn pruned_overwrite_chains_preserve_equalities_and_reject_corrupted_models() {
    let (mut s, a, b, i, e) = fixture();
    let index_sort = s.term_sort(i).unwrap();
    let element_sort = s.term_sort(e).unwrap();
    let j = constant(&mut s, "j", index_sort);
    let f = constant(&mut s, "f", element_sort);
    for operands in [[i, j], [e, f]] {
        let distinct = s.construct(Operator::Distinct, &operands).unwrap();
        s.assert(distinct, None).unwrap();
    }
    for index in [i, j] {
        let read = s.select(a, index).unwrap();
        let equal = s.construct(Operator::Equal, &[read, f]).unwrap();
        s.assert(equal, None).unwrap();
    }
    let mut stored = a;
    for _ in 0..16 {
        for index in [i, j] {
            stored = s.store(stored, index, e).unwrap();
        }
    }
    let equal = s.construct(Operator::Equal, &[stored, b]).unwrap();
    s.assert(equal, None).unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    assert!(s.array_state.trace.evaluated);
    assert!(
        s.array_state.trace.lemmas.iter().sum::<usize>() < s.array_state.trace.instances as usize
    );
    let old = s.current_model_handle().unwrap();
    s.array_state.fault = ArrayFault::SwapLiftedRows;
    assert_eq!(
        s.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Unknown(UnknownReason::InternalFault(
            CheckPhase::OriginalEvaluation
        )))
    );
    assert!(!s.array_state.trace.evaluated);
    assert!(s.current_model_handle().is_none());
    assert_eq!(s.serialize_model(old), Err(ModelAccessError::StaleModel));
    assert_eq!(checked(&mut s), CheckStatus::Sat);
}

#[test]
fn pruned_unsat_checks_reject_a_planted_lemma_fault() {
    let (mut s, a, _, i, e) = fixture();
    let index_sort = s.term_sort(i).unwrap();
    let j = constant(&mut s, "j", index_sort);
    let mut stored = s.store(a, j, e).unwrap();
    for _ in 0..16 {
        stored = s.store(stored, i, e).unwrap();
    }
    let read = s.select(stored, i).unwrap();
    let different = s.construct(Operator::Distinct, &[read, e]).unwrap();
    s.assert(different, None).unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    assert!(s.array_state.trace.matched && s.array_state.trace.certified);
    assert!(
        s.array_state.trace.lemmas.iter().sum::<usize>() < s.array_state.trace.instances as usize
    );
    s.array_state.fault = ArrayFault::AlterLemma;
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::Array(ArrayUnknownReason::InstanceRejected))
    );
    assert!(s.current_model_handle().is_none());
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
}

#[test]
fn lazy_proposals_leave_the_final_certificate_veto_mandatory() {
    let (mut s, a, b, i, e) = fixture();
    let index_sort = s.term_sort(i).unwrap();
    let array_sort = s.term_sort(a).unwrap();
    let j = constant(&mut s, "j", index_sort);
    let c = constant(&mut s, "c", array_sort);
    let different_indices = s.construct(Operator::Distinct, &[i, j]).unwrap();
    let first = s.store(a, i, e).unwrap();
    let left = s.store(first, j, e).unwrap();
    let first = s.store(a, j, e).unwrap();
    let right = s.store(first, i, e).unwrap();
    let conflict = s.construct(Operator::Distinct, &[left, right]).unwrap();
    let other = s.store(b, i, e).unwrap();
    let compared = s.construct(Operator::Equal, &[other, c]).unwrap();
    for term in [different_indices, conflict, compared] {
        s.assert(term, None).unwrap();
    }
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    crate::engine::encode::set_certificate_fault("producer");
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert!(s.current_model_handle().is_none());
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    s.array_state.fault = ArrayFault::AlterLemma;
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::Array(ArrayUnknownReason::InstanceRejected))
    );
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
}

#[test]
fn array_session_native_construction_requires_the_array_logic() {
    let mut s = Session::new();
    let i = s.declare_sort("I").unwrap();
    assert_eq!(
        s.declare_array_sort(i, i),
        Err(SessionError::ArrayLogicRequired)
    );
}

fn checked(s: &mut Session) -> CheckStatus {
    s.check(&[], CheckLimits::default()).unwrap()
}

fn row_unsat() -> Session {
    let (mut s, a, _, i, e) = fixture();
    let stored = s.store(a, i, e).unwrap();
    let read = s.select(stored, i).unwrap();
    let different = s.construct(Operator::Distinct, &[read, e]).unwrap();
    s.assert(different, None).unwrap();
    s
}

fn cached_problem() -> Session {
    let (mut s, a, b, i, e) = fixture();
    let stored = s.store(a, i, e).unwrap();
    let equal = s.construct(Operator::Equal, &[stored, b]).unwrap();
    s.assert(equal, None).unwrap();
    s
}

#[test]
fn array_session_every_admission_refusal_is_reasoned_unknown_and_pop_recovers() {
    for (case, reason) in [
        ("nested", ArrayUnknownReason::NestedArray),
        ("interpreted", ArrayUnknownReason::InterpretedSort),
        ("constant", ArrayUnknownReason::ConstantArray),
        ("function", ArrayUnknownReason::UnsupportedFunction),
        ("signature", ArrayUnknownReason::InvalidSignature),
        ("handle", ArrayUnknownReason::InvalidHandle),
    ] {
        let mut s = session();
        let i = s.declare_sort("I").unwrap();
        let e = s.declare_sort("E").unwrap();
        s.push(1).unwrap();
        let array = s.declare_array_sort(i, e).unwrap();
        match case {
            "nested" => {
                s.declare_array_sort(array, e).unwrap();
            }
            "interpreted" => {
                s.declare_array_sort(s.bool_sort(), e).unwrap();
            }
            "constant" => {
                let declaration = s.declare("constant", &[e], array).unwrap();
                s.scopes.last_mut().unwrap().array_roles[0].constant_array = Some(declaration);
            }
            "function" => {
                s.declare("foreign_function", &[i], e).unwrap();
            }
            "signature" => {
                let declaration = s.declare("bad_select", &[i], e).unwrap();
                s.scopes.last_mut().unwrap().array_roles[0].select = declaration;
            }
            "handle" => {
                let other = Session::new();
                s.scopes.last_mut().unwrap().array_roles[0].array = other.bool_sort();
            }
            _ => unreachable!(),
        }
        assert_eq!(
            checked(&mut s),
            CheckStatus::Unknown(UnknownReason::Array(reason)),
            "{case}"
        );
        assert!(s.current_model_handle().is_none(), "{case}");
        s.pop(1).unwrap();
        assert_eq!(checked(&mut s), CheckStatus::Sat, "{case}");
    }
}

#[test]
fn array_session_exhausted_bounds_do_not_poison_the_next_supported_check() {
    for (nodes, lemmas, reason) in [
        (0, 1_000_000, ArrayUnknownReason::NodeBound),
        (1_000_000, 0, ArrayUnknownReason::LemmaBound),
    ] {
        let mut s = row_unsat();
        s.array_state.budget = ArrayBudget { nodes, lemmas };
        assert_eq!(
            checked(&mut s),
            CheckStatus::Unknown(UnknownReason::Array(reason))
        );
        assert!(s.current_model_handle().is_none());
        s.array_state.budget = ArrayBudget::default();
        assert_eq!(checked(&mut s), CheckStatus::Unsat);
    }
}

fn veto_false(fault: ArrayFault, assumption: bool) {
    let (mut s, _, _, _, _) = fixture();
    let boolean = s.bool_sort();
    let p = constant(&mut s, "p", boolean);
    if !assumption {
        s.assert(p, None).unwrap();
    }
    let assumptions = if assumption { vec![p] } else { vec![] };
    assert_eq!(
        s.check(&assumptions, CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let old = s.current_model_handle().unwrap();
    s.array_state.fault = fault;
    assert_eq!(
        s.check(&assumptions, CheckLimits::default()),
        Ok(CheckStatus::Unknown(UnknownReason::InternalFault(
            CheckPhase::OriginalEvaluation,
        )))
    );
    assert_eq!(
        s.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::InternalFault(
            CheckPhase::OriginalEvaluation,
        )))
    );
    assert!(s.check_stats().is_none());
    assert!(!s.is_unusable());
    assert!(s.current_model_handle().is_none());
    assert!(s.current_model().is_none());
    assert_eq!(s.serialize_model(old), Err(ModelAccessError::StaleModel));
    assert_eq!(
        s.check(&assumptions, CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
}

#[test]
fn array_session_false_original_assertion_vetoes_sat_and_model_then_recovers() {
    veto_false(ArrayFault::FalseAssertion, false);
}

#[test]
fn array_session_false_temporary_assumption_vetoes_sat_and_model_then_recovers() {
    veto_false(ArrayFault::FalseAssumption, true);
}

#[test]
fn array_session_swapped_lift_rows_are_internal_faults_and_cold_failure_latches() {
    let (mut s, a, b, i, e) = fixture();
    let element_sort = s.term_sort(e).unwrap();
    let f = constant(&mut s, "f", element_sort);
    let distinct = s.construct(Operator::Distinct, &[e, f]).unwrap();
    s.assert(distinct, None).unwrap();
    for (array, element) in [(a, e), (b, f)] {
        let read = s.select(array, i).unwrap();
        let equality = s.construct(Operator::Equal, &[read, element]).unwrap();
        s.assert(equality, None).unwrap();
    }
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    let old = s.current_model_handle().unwrap();
    s.array_state.fault = ArrayFault::SwapLiftedRows;
    let prepared = s
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let (result, panicked) = s.check_prepared_competition(prepared);
    assert!(!panicked);
    assert_eq!(
        library_session_status(result.clone()),
        "error(Internal(OriginalEvaluation))"
    );
    assert_eq!(
        result,
        Ok(CheckStatus::Unknown(UnknownReason::InternalFault(
            CheckPhase::OriginalEvaluation,
        )))
    );
    assert_eq!(s.array_state.trace.engine_status, "sat");
    assert_eq!(s.array_state.trace.stage, "evaluation");
    assert!(!s.array_state.trace.evaluated);
    assert_eq!(
        s.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::InternalFault(
            CheckPhase::OriginalEvaluation,
        )))
    );
    assert!(s.check_stats().is_none());
    assert!(s.current_model_handle().is_none());
    assert!(s.current_model().is_none());
    assert_eq!(s.serialize_model(old), Err(ModelAccessError::StaleModel));
    assert!(!s.is_unusable());
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    for unusable in [false, true] {
        s.array_state.fault = ArrayFault::SwapLiftedRows;
        assert_eq!(
            s.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Unknown(UnknownReason::InternalFault(
                CheckPhase::OriginalEvaluation,
            )))
        );
        assert_eq!(s.is_unusable(), unusable);
    }
    assert_eq!(
        s.check(&[], CheckLimits::default()),
        Err(CheckError::Unusable(CheckPhase::OriginalEvaluation))
    );
    s.reset().unwrap();
    assert!(!s.is_unusable());
    assert_eq!(checked(&mut s), CheckStatus::Sat);
}

#[test]
fn array_session_evaluation_refusal_withholds_sat_and_model_then_recovers() {
    let (mut s, a, _, i, e) = fixture();
    let boolean = s.bool_sort();
    let p = constant(&mut s, "p", boolean);
    s.assert(p, None).unwrap();
    let read = s.select(a, i).unwrap();
    let equality = s.construct(Operator::Equal, &[read, e]).unwrap();
    s.assert(equality, None).unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    let old = s.current_model_handle().unwrap();

    s.array_state.fault = ArrayFault::OmitModelEntry;
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::Array(ArrayUnknownReason::EvaluationRefused))
    );
    assert_eq!(s.array_state.trace.engine_status, "sat");
    assert!(!s.array_state.trace.evaluated);
    assert!(s.current_model_handle().is_none());
    assert_eq!(s.serialize_model(old), Err(ModelAccessError::StaleModel));
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    assert!(s.array_state.trace.evaluated);
}

#[test]
fn array_session_altered_lemma_withholds_unsat_then_corrected_check_succeeds() {
    let mut s = row_unsat();
    s.array_state.fault = ArrayFault::AlterLemma;
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::Array(ArrayUnknownReason::InstanceRejected))
    );
    assert!(!s.array_state.trace.matched);
    assert!(s.current_model_handle().is_none());
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
}

#[test]
fn array_session_uf_certificate_veto_is_mandatory_in_every_build_and_recovers() {
    let mut s = row_unsat();
    crate::engine::encode::set_certificate_fault("producer");
    assert_eq!(
        checked(&mut s),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert!(s.current_model_handle().is_none());
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    assert!(matches!(
        s.current_result.as_ref().unwrap().kind,
        ResultKind::CertifiedUnsat(_, crate::certify::UnsatEvidenceLevel::Lemma)
    ));
}

#[test]
fn array_session_assumptions_are_temporary_and_reduced_with_the_originals() {
    let (mut s, _, _, _, _) = fixture();
    let boolean = s.bool_sort();
    let p = constant(&mut s, "p", boolean);
    let not_p = s.construct(Operator::Not, &[p]).unwrap();
    s.assert(not_p, None).unwrap();
    assert_eq!(
        s.check(&[p], CheckLimits::default()),
        Ok(CheckStatus::Unsat)
    );
    assert_eq!(s.assertions().count(), 1);
    assert_eq!(checked(&mut s), CheckStatus::Sat);
}

#[test]
fn array_session_one_hundred_repeated_checks_add_no_terms_or_declarations() {
    let mut s = cached_problem();
    let before = s.stats();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    assert!(s.array_state.trace.witnesses > 0);
    let first = s.stats();
    for iteration in 0..100 {
        assert_eq!(checked(&mut s), CheckStatus::Sat, "{iteration}");
        let after = s.stats();
        assert_eq!(
            after.storage.live_terms, first.storage.live_terms,
            "{iteration}"
        );
        assert_eq!(
            after.storage.live_declarations, first.storage.live_declarations,
            "{iteration}"
        );
        assert_eq!(
            after.active_assertions, first.active_assertions,
            "{iteration}"
        );
    }
    if let Ok(path) = std::env::var("ARRAY_SESSION_STORAGE_RECORD") {
        std::fs::write(path,format!(
            "{{\"before_terms\":{},\"first_terms\":{},\"after_100_terms\":{},\"before_declarations\":{},\"first_declarations\":{},\"after_100_declarations\":{}}}\n",
            before.storage.live_terms,first.storage.live_terms,s.stats().storage.live_terms,
            before.storage.live_declarations,first.storage.live_declarations,s.stats().storage.live_declarations)).unwrap();
    }
}

#[test]
fn array_session_pop_never_promotes_generated_lemmas_or_witnesses_to_originals() {
    let mut s = cached_problem();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    let outer = s.stats();
    let assertions = s.assertions().cloned().collect::<Vec<_>>();
    s.push(1).unwrap();
    let role = s.array_roles().next().unwrap();
    let a = s.apply(s.lookup_declaration("a").unwrap(), &[]).unwrap();
    let b = s.apply(s.lookup_declaration("b").unwrap(), &[]).unwrap();
    let different = s.construct(Operator::Distinct, &[a, b]).unwrap();
    s.assert(different, None).unwrap();
    if std::env::var_os("ARRAY_SESSION_KEEP_PLANT").is_some() {
        s.array_state.fault = ArrayFault::KeepAcrossPop;
    }
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    let inner = s.stats();
    s.pop(1).unwrap();
    assert_eq!(s.assertions().cloned().collect::<Vec<_>>(), assertions);
    assert_eq!(s.stats().storage.live_terms, inner.storage.live_terms);
    assert_eq!(
        s.stats().storage.live_declarations,
        inner.storage.live_declarations
    );
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    assert_eq!(s.stats().storage.live_terms, inner.storage.live_terms);
    assert_eq!(
        s.stats().storage.live_declarations,
        inner.storage.live_declarations
    );
    assert_eq!(s.stats().active_assertions, outer.active_assertions);
    assert_eq!(s.array_roles().next().unwrap(), role);
}

#[test]
fn array_session_popped_operators_and_reset_contexts_do_not_poison_later_checks() {
    let (mut s, _, _, _, _) = fixture();
    let role = s.array_roles().next().unwrap();
    s.push(1).unwrap();
    s.declare_array_sort(role.element, role.index).unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    s.pop(1).unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    s.reset_assertions().unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
    s.reset_with_config(SessionConfig {
        logic: Logic::QfAx,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    assert_eq!(checked(&mut s), CheckStatus::Sat);
}

#[test]
fn array_session_proof_mode_and_unsat_core_requests_have_named_errors() {
    let error = Session::try_with_config(SessionConfig {
        logic: Logic::QfAx,
        proof_mode: ProofMode::Enabled,
    })
    .err()
    .unwrap();
    assert!(matches!(
        error,
        SessionError::UnsupportedProofLogic(Logic::QfAx) | SessionError::ProofsUnavailable
    ));
    let mut s = row_unsat();
    // Certify builds serve array cores; the others refuse them by name.
    #[cfg(not(feature = "certify"))]
    assert_eq!(
        s.set_produce_unsat_cores(true),
        Err(SessionError::UnsupportedArrayUnsatCores)
    );
    #[cfg(feature = "certify")]
    assert_eq!(s.set_produce_unsat_cores(true), Ok(()));
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    #[cfg(not(feature = "certify"))]
    assert_eq!(
        s.named_core_check(),
        Err(NamedCoreAccessError::UnsupportedArrayLogic)
    );
    #[cfg(feature = "certify")]
    assert!(s.named_core_check().is_ok());
}

#[test]
fn array_session_stopped_check_recovers_without_retaining_a_result() {
    let mut s = cached_problem();
    assert_eq!(
        s.check(
            &[],
            CheckLimits {
                timeout: Some(Duration::ZERO),
                cancellation: None
            }
        ),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::TimedOut
        )))
    );
    assert!(s.current_model_handle().is_none());
    assert_eq!(checked(&mut s), CheckStatus::Sat);
}

fn library_session_status(result: Result<CheckStatus, CheckError>) -> String {
    match result {
        Ok(CheckStatus::Sat) => "sat".to_owned(),
        Ok(CheckStatus::Unsat) => "unsat".to_owned(),
        Ok(CheckStatus::Unknown(UnknownReason::InternalFault(phase))) => {
            format!("error({:?})", CheckError::Internal(phase))
        }
        Ok(CheckStatus::Unknown(reason)) => format!("unknown({reason:?})"),
        Err(error) => format!("error({error:?})"),
    }
}

#[test]
#[ignore = "requires the frozen library input list"]
fn library_session_sample() {
    use std::io::Write;
    use std::time::Instant;
    let listing = std::env::var("ARRAY_CHAIN_LIST").unwrap();
    let output = std::env::var("ARRAY_CHAIN_OUTPUT").unwrap();
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(output)
        .unwrap();
    for line in std::fs::read_to_string(listing).unwrap().lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        assert_eq!(fields.len(), 4);
        let parsed = Instant::now();
        let mut s = Session::array_reference_session_for_test(
            fields[0],
            &std::fs::read_to_string(fields[2]).unwrap(),
            &std::fs::read_to_string(fields[3]).unwrap(),
        )
        .unwrap();
        let parse_time = parsed.elapsed().as_secs_f64();
        for (name, bound) in [
            ("ARRAY_CHAIN_NODES", &mut s.array_state.budget.nodes),
            ("ARRAY_CHAIN_LEMMAS", &mut s.array_state.budget.lemmas),
        ] {
            if let Ok(value) = std::env::var(name) {
                *bound = value.parse().unwrap();
            }
        }
        match std::env::var("ARRAY_CHAIN_PLANT")
            .unwrap_or_default()
            .as_str()
        {
            "" => {}
            "alter-lemma" => s.array_state.fault = ArrayFault::AlterLemma,
            other => panic!("unsupported Session plant {other}"),
        }
        let before = s.stats().storage;
        let result = s.check(&[], CheckLimits::default());
        let after = s.stats().storage;
        let trace = &s.array_state.trace;
        let status = library_session_status(result);
        let mut row = vec![
            fields[0].to_owned(),
            fields[1].to_owned(),
            status,
            trace.stage.to_owned(),
            trace.engine_status.to_owned(),
            trace.arrays.to_string(),
            trace.index_terms.to_string(),
            trace.witnesses.to_string(),
            trace.lemmas[0].to_string(),
            trace.lemmas[1].to_string(),
            trace.lemmas[2].to_string(),
            trace.instances.to_string(),
            before.live_terms.to_string(),
            after.live_terms.to_string(),
            before.live_declarations.to_string(),
            after.live_declarations.to_string(),
            trace.evaluated.to_string(),
            trace.matched.to_string(),
            trace.matched_counts[0].to_string(),
            trace.matched_counts[1].to_string(),
            trace.matched_counts[2].to_string(),
            if trace.engine_status == "unsat" {
                trace.certified.to_string()
            } else {
                String::new()
            },
            "0".to_owned(),
        ];
        let mut seconds = trace.seconds;
        seconds[0] = parse_time;
        row.extend(seconds.map(|value| format!("{value:.9}")));
        assert_eq!(row.len(), 32);
        let row = row
            .into_iter()
            .map(|value| {
                value
                    .replace('\t', "\\t")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r")
            })
            .collect::<Vec<_>>()
            .join("\t")
            + "\n";
        output.write_all(row.as_bytes()).unwrap();
        output.flush().unwrap();
        output.sync_data().unwrap();
    }
    if let Ok(path) = std::env::var("ARRAY_CHAIN_MEMORY") {
        let status = std::fs::read_to_string("/proc/self/status").unwrap();
        let peak = status
            .lines()
            .find_map(|line| line.strip_prefix("VmHWM:"))
            .unwrap()
            .trim()
            .strip_suffix("kB")
            .unwrap()
            .trim();
        std::fs::write(path, format!("{peak}\n")).unwrap();
    }
}

#[test]
fn array_session_stop_after_witness_creation_reuses_the_cache_and_recovers() {
    use std::cell::Cell;
    use std::rc::Rc;
    fn prepared(s: &mut Session, limit: Duration, polls: Rc<Cell<u64>>) -> PreparedCheck {
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(limit),
                cancellation: None,
            },
            move || {
                polls.set(polls.get() + 1);
                Duration::from_nanos(polls.get())
            },
        );
        s.prepare_controlled_query_inputs_with_control(
            &[],
            CheckLimits {
                timeout: Some(limit),
                cancellation: None,
            },
            control,
        )
        .unwrap()
    }
    let mut probe = cached_problem();
    let polls = Rc::new(Cell::new(0));
    let ready = prepared(&mut probe, Duration::MAX, Rc::clone(&polls));
    assert_eq!(probe.check_prepared(ready), Ok(CheckStatus::Sat));
    let count = polls.get();
    let mut observed = false;
    for part in 1..16 {
        let mut s = cached_problem();
        let before = s.stats().storage.live_declarations;
        let limit = Duration::from_nanos(count * part / 16);
        let ready = prepared(&mut s, limit, Rc::new(Cell::new(0)));
        let result = s.check_prepared(ready);
        if s.stats().storage.live_declarations > before
            && result
                == Ok(CheckStatus::Unknown(UnknownReason::Stopped(
                    StopReason::TimedOut,
                )))
        {
            let partial = s.stats().storage.live_declarations;
            assert!(s.current_model_handle().is_none());
            assert_eq!(checked(&mut s), CheckStatus::Sat);
            assert_eq!(s.stats().storage.live_declarations, partial);
            observed = true;
            break;
        }
    }
    assert!(
        observed,
        "one deterministic stop must follow witness creation"
    );
}

/// Apart indices and an update refute the unnamed read only with a read-over-write lemma at the
/// other index; `spare` is consistent with every other assertion.
#[cfg(feature = "certify")]
const CORE_SOURCE: &str = "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)
    (declare-fun a () (Array I E))(declare-fun b () (Array I E))
    (declare-fun i () I)(declare-fun j () I)(declare-fun e () E)
    (assert (! (= (select a i) e) :named spare))(assert (! (distinct i j) :named apart))
    (assert (! (= b (store a i e)) :named update))(assert (distinct (select b j) (select a j)))
    (check-sat)";

/// A check's query and the core base it left.
#[cfg(feature = "certify")]
type CheckBase = (QuerySnapshot, Option<Box<QuerySnapshot>>);

/// Runs `source` as the CLI does, selecting the array logic by a reset that keeps named cores
/// on, and returns the session with each check's query and the core base it left.
#[cfg(feature = "certify")]
fn core_session(source: &str) -> (Session, Vec<CheckBase>) {
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::reader::{ReadOutcome, SExprReader};
    let mut reader = SExprReader::new("array-core-tests.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut s = Session::new();
    s.set_produce_unsat_cores(true).unwrap();
    let mut checks = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        match execute(&mut s, form, CheckLimits::default()).unwrap().kind {
            CommandOutcomeKind::Request(CommandRequest::SetLogic(Logic::QfAx)) => {
                s.reset_with_config(SessionConfig {
                    logic: Logic::QfAx,
                    proof_mode: ProofMode::Disabled,
                })
                .unwrap();
                s.set_produce_unsat_cores(true).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                let query = prepared.snapshot().cloned().unwrap();
                s.check_prepared(prepared).unwrap();
                checks.push((query, s.array_state.core_base.clone()));
            }
            _ => {}
        }
    }
    (s, checks)
}

/// The live script the CLI hands a core request: the source's forms without its checks.
#[cfg(feature = "certify")]
fn live_script(source: &str) -> String {
    source.replace("(check-sat)", "")
}

#[cfg(feature = "certify")]
fn named_ids(query: &QuerySnapshot, names: &[&str]) -> Vec<AssertionId> {
    names
        .iter()
        .map(|name| {
            query
                .assertions()
                .iter()
                .find(|a| a.original_name.as_deref() == Some(*name))
                .unwrap()
                .id
        })
        .collect()
}

#[cfg(feature = "certify")]
#[test]
fn array_named_core_shrinks_on_the_refuted_query_and_re_solves_through_the_array_route() {
    let (s, checks) = core_session(CORE_SOURCE);
    let (query, base) = &checks[0];
    let base = base.as_ref().unwrap();
    assert_eq!(
        s.array_core_base(query).map(QuerySnapshot::generation),
        Some(query.generation())
    );
    // The base keeps the originals with their own ids and names, then only unnamed lemmas.
    let (originals, lemmas) = base.assertions().split_at(query.assertions().len());
    assert!(originals
        .iter()
        .zip(query.assertions())
        .all(|(kept, asked)| kept.id == asked.id && kept.original_name == asked.original_name));
    assert!(!lemmas.is_empty() && lemmas.iter().all(|l| l.original_name.is_none()));
    assert_eq!(
        s.checked_named_core(query, &live_script(CORE_SOURCE), CheckLimits::default()),
        Ok(vec!["apart".to_owned(), "update".to_owned()])
    );
}

#[cfg(feature = "certify")]
#[test]
fn array_named_core_refuses_a_core_base_kept_for_another_check() {
    let twice = format!("{CORE_SOURCE}(check-sat)");
    let (mut s, checks) = core_session(&twice);
    let (query, _) = &checks[1];
    s.array_state.core_base = checks[0].1.clone();
    assert_eq!(
        s.checked_named_core(query, &live_script(&twice), CheckLimits::default()),
        Err(NamedCoreRefusal::QueryMismatch)
    );
    s.array_state.core_base = None;
    assert_eq!(
        s.checked_named_core(query, &live_script(&twice), CheckLimits::default()),
        Err(NamedCoreRefusal::QueryMismatch)
    );
    s.array_state.core_base = checks[1].1.clone();
    assert_eq!(
        s.checked_named_core(query, &live_script(&twice), CheckLimits::default()),
        Ok(vec!["apart".to_owned(), "update".to_owned()])
    );
}

#[cfg(feature = "certify")]
#[test]
fn array_core_base_is_kept_only_for_a_refuted_check_under_named_cores() {
    let mut s = row_unsat();
    assert_eq!(checked(&mut s), CheckStatus::Unsat);
    assert!(s.array_state.core_base.is_none());
    let source = format!(
        "{CORE_SOURCE}(reset-assertions)(declare-sort I 0)(declare-sort E 0)
        (declare-fun a () (Array I E))(declare-fun b () (Array I E))(assert (= a b))(check-sat)"
    );
    let (s, checks) = core_session(&source);
    assert!(checks[0].1.is_some());
    assert!(checks[1].1.is_none() && s.array_state.core_base.is_none());
}

#[cfg(feature = "certify")]
#[test]
fn array_self_check_answers_only_what_the_array_route_certified() {
    use crate::engine::unsat_core::selfcheck::{self_check, SelfCheckOutcome, SelfCheckReason};
    let check = |source: &str, query: &QuerySnapshot, core: &[AssertionId], limits| {
        self_check(
            source,
            query,
            core,
            &CheckControl::new(&limits),
            &mut EngineStats::default(),
        )
    };
    let (_, checks) = core_session(CORE_SOURCE);
    let query = &checks[0].0;
    let core = named_ids(query, &["apart", "update"]);
    assert_eq!(
        check(CORE_SOURCE, query, &core, CheckLimits::default()),
        SelfCheckOutcome::Verified
    );
    // Without `apart` the indices may meet: the route's sat sends the check to the full list.
    assert_eq!(
        check(
            CORE_SOURCE,
            query,
            &named_ids(query, &["update"]),
            CheckLimits::default()
        ),
        SelfCheckOutcome::FullListVerified
    );
    // A vetoed certificate refutes nothing: the core's re-solve falls back to the full list.
    crate::engine::encode::set_certificate_fault("producer");
    assert_eq!(
        check(CORE_SOURCE, query, &core, CheckLimits::default()),
        SelfCheckOutcome::FullListVerified
    );
    let stopped = CheckLimits {
        timeout: Some(Duration::ZERO),
        cancellation: None,
    };
    assert_eq!(
        check(CORE_SOURCE, query, &core, stopped),
        SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped)
    );
    // A function symbol is outside the array route: no answer, though the uninterpreted route
    // alone would refute `false`.
    let outside = "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)(declare-fun f (I) E)
        (assert (! false :named never))(check-sat)";
    let (_, checks) = core_session(outside);
    let query = &checks[0].0;
    assert_eq!(
        check(
            outside,
            query,
            &named_ids(query, &["never"]),
            CheckLimits::default()
        ),
        SelfCheckOutcome::Unavailable(SelfCheckReason::Unknown)
    );
}
