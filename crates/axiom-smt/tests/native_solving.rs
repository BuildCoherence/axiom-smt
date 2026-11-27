use std::time::Duration;

use axiom_smt::check_control::StopReason;
use axiom_smt::command::{execute, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::{CancellationToken, CheckLimits, Logic};
#[cfg(feature = "proofs")]
use axiom_smt::query::{ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{
    CheckError, CheckStatus, ModelAccessError, Session, SessionError, UnknownReason,
};
use axiom_smt::term::{Operator, Term, TermError};

fn equal(session: &mut Session, left: Term, right: Term) -> Term {
    session.construct(Operator::Equal, &[left, right]).unwrap()
}

fn distinct(session: &mut Session, left: Term, right: Term) -> Term {
    session
        .construct(Operator::Distinct, &[left, right])
        .unwrap()
}

fn check(session: &mut Session) -> CheckStatus {
    session.check(&[], CheckLimits::default()).unwrap()
}

#[test]
fn internal_string_syntax_leaves_native_qf_uf_baseline_unchanged() {
    let mut session = Session::new();
    assert_eq!(session.config().logic, Logic::QfUf);
    assert_eq!(session.stats().storage.live_sorts, 1);
    assert_eq!(
        session.lookup_sort("String"),
        Err(SessionError::UnknownSort("String".into()))
    );
    assert_eq!(
        session.lookup_sort("RegLan"),
        Err(SessionError::UnknownSort("RegLan".into()))
    );

    let string_named_uf = session.declare_sort("String").unwrap();
    let element = session.declare("element", &[], string_named_uf).unwrap();
    let predicate = session
        .declare("predicate", &[string_named_uf], session.bool_sort())
        .unwrap();
    let element = session.apply(element, &[]).unwrap();
    let atom = session.apply(predicate, &[element]).unwrap();
    assert_eq!(session.stats().storage.live_sorts, 2);
    assert_eq!(session.lookup_sort("String"), Ok(string_named_uf));

    session.push(1).unwrap();
    session.assert(atom, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let model = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(model, atom).unwrap().as_bool(),
        Some(true)
    );
    session.pop(1).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    assert_eq!(session.stats().storage.live_sorts, 2);
    assert_eq!(session.stats().active_sorts, 2);
}

#[test]
fn congruence_pop_and_new_application_use_current_total_model() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a_decl = session.declare("a", &[], u).unwrap();
    let b_decl = session.declare("b", &[], u).unwrap();
    let f = session.declare("f", &[u], u).unwrap();
    let h = session.declare("h", &[u], u).unwrap();
    let p = session.declare("p", &[u], session.bool_sort()).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let fa = session.apply(f, &[a]).unwrap();
    let fb = session.apply(f, &[b]).unwrap();
    let eq = equal(&mut session, a, b);
    session.assert(eq, None).unwrap();
    session.push(1).unwrap();
    let bad = distinct(&mut session, fa, fb);
    session.assert(bad, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
    assert!(session.current_model_handle().is_none());

    session.pop(1).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let model = session.current_model_handle().unwrap();
    let new_fa = session.apply(f, &[a]).unwrap();
    let new_ha = session.apply(h, &[a]).unwrap();
    let new_pfa = session.apply(p, &[new_fa]).unwrap();
    let new_equal = equal(&mut session, new_fa, fb);
    assert_eq!(session.get_value(model, new_fa).unwrap().sort(), u);
    assert_eq!(session.get_value(model, new_ha).unwrap().sort(), u);
    assert_eq!(
        session.get_value(model, new_pfa).unwrap().sort(),
        session.bool_sort()
    );
    assert_eq!(
        session.get_value(model, new_equal).unwrap().as_bool(),
        Some(true)
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
}

#[test]
fn boolean_congruence_bool_arguments_and_nested_uninterpreted_ite() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a_decl = session.declare("a", &[], u).unwrap();
    let b_decl = session.declare("b", &[], u).unwrap();
    let p = session.declare("p", &[u], session.bool_sort()).unwrap();
    let g = session.declare("g", &[session.bool_sort()], u).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let pa = session.apply(p, &[a]).unwrap();
    let pb = session.apply(p, &[b]).unwrap();
    let ga = session.apply(g, &[pa]).unwrap();
    let gb = session.apply(g, &[pb]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let inner = session.construct(Operator::Ite, &[truth, ga, gb]).unwrap();
    let outer = session.construct(Operator::Ite, &[pa, inner, ga]).unwrap();
    let eq = equal(&mut session, a, b);
    session.assert(eq, None).unwrap();
    session.push(1).unwrap();
    let bool_bad = distinct(&mut session, pa, pb);
    session.assert(bool_bad, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
    session.pop(1).unwrap();
    session.push(1).unwrap();
    let nested_bad = distinct(&mut session, outer, gb);
    session.assert(nested_bad, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
    session.pop(1).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
}

#[test]
fn disequality_in_one_sort_does_not_block_equality_in_another() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let v = session.declare_sort("V").unwrap();
    let u0_decl = session.declare("u0", &[], u).unwrap();
    let u1_decl = session.declare("u1", &[], u).unwrap();
    let v0_decl = session.declare("v0", &[], v).unwrap();
    let v1_decl = session.declare("v1", &[], v).unwrap();
    let u0 = session.apply(u0_decl, &[]).unwrap();
    let u1 = session.apply(u1_decl, &[]).unwrap();
    let v0 = session.apply(v0_decl, &[]).unwrap();
    let v1 = session.apply(v1_decl, &[]).unwrap();
    let u_disequality = distinct(&mut session, u0, u1);
    let u_equality = equal(&mut session, u0, u1);
    let v_equality = equal(&mut session, v0, v1);
    session.assert(u_disequality, None).unwrap();
    session.assert(v_equality, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let model = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(model, u_disequality).unwrap().as_bool(),
        Some(true)
    );
    assert_eq!(
        session.get_value(model, u_equality).unwrap().as_bool(),
        Some(false)
    );
    assert_eq!(
        session.get_value(model, v_equality).unwrap().as_bool(),
        Some(true)
    );

    session.assert(u_equality, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
}

#[test]
fn dropped_and_rejected_admitted_checks_preserve_committed_model() {
    let mut session = Session::new();
    let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(declaration, &[]).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let handle = session.current_model_handle().unwrap();
    let model = session.serialize_model(handle).unwrap();
    let value = session.get_value(handle, p).unwrap();
    let delayed = session
        .prepare_controlled_query(&[p], CheckLimits::default())
        .unwrap();
    for stopped in [false, true] {
        let cancellation = CancellationToken::new();
        if stopped {
            cancellation.cancel();
        }
        let prepared = session
            .prepare_controlled_query(
                &[p],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert_eq!(prepared.stop_reason().is_some(), stopped);
        drop(prepared);
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(session.current_model_handle(), Some(handle));
        assert_eq!(session.serialize_model(handle).unwrap(), model);
        assert_eq!(session.get_value(handle, p).unwrap(), value);
    }
    assert_eq!(
        session.check_prepared(delayed),
        Err(CheckError::Input(SessionError::StaleQuery))
    );
    assert_eq!(session.current_model_handle(), Some(handle));
    assert_eq!(session.get_value(handle, p).unwrap(), value);
    assert_eq!(
        session.check(&[p], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    assert_ne!(session.current_model_handle(), Some(handle));
    assert_eq!(
        session.get_value(handle, p),
        Err(ModelAccessError::StaleModel)
    );
}

#[test]
fn assumptions_errors_and_stops_preserve_or_replace_current_result_at_admission() {
    let mut session = Session::new();
    let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let first = session.current_model_handle().unwrap();
    let generation = session.query_generation();
    let invalid = session.bool_const(true).unwrap();
    assert_eq!(
        session.check(&[invalid], CheckLimits::default()),
        Err(CheckError::Input(SessionError::InvalidAssumption(invalid)))
    );
    assert_eq!(session.query_generation(), generation);
    assert_eq!(session.get_value(first, p).unwrap().as_bool(), Some(false));

    assert_eq!(
        session.check(&[p, p], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let second = session.current_model_handle().unwrap();
    assert_eq!(session.get_value(second, p).unwrap().as_bool(), Some(true));
    assert_eq!(
        session.get_value(first, p),
        Err(ModelAccessError::StaleModel)
    );
    assert_eq!(
        session.check(&[p, not_p], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert!(session.current_model_handle().is_none());

    let cancellation = CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        session
            .check(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        session
            .check(
                &[],
                CheckLimits {
                    timeout: Some(Duration::ZERO),
                    ..CheckLimits::default()
                },
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::TimedOut))
    );
    assert_eq!(check(&mut session), CheckStatus::Sat);
    assert_eq!(
        session
            .get_value(session.current_model_handle().unwrap(), p)
            .unwrap()
            .sort(),
        session.bool_sort()
    );
}

#[test]
fn model_handles_reject_foreign_stale_and_retired_terms_after_redeclare_and_reset() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let model = session.current_model_handle().unwrap();
    let mut foreign = Session::new();
    assert_eq!(check(&mut foreign), CheckStatus::Sat);
    let foreign_model = foreign.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(foreign_model, p),
        Err(ModelAccessError::ForeignModel)
    );
    let foreign_term = foreign.bool_const(true).unwrap();
    assert_eq!(
        session.get_value(model, foreign_term),
        Err(ModelAccessError::Input(SessionError::Term(
            TermError::ForeignContext
        )))
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.get_value(model, p),
        Err(ModelAccessError::StaleModel)
    );
    let replacement = session.declare("p", &[], session.bool_sort()).unwrap();
    let new_p = session.apply(replacement, &[]).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let new_model = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(new_model, p),
        Err(ModelAccessError::Input(SessionError::RetiredDeclaration))
    );
    assert!(session.get_value(new_model, new_p).is_ok());
    session.reset().unwrap();
    assert_eq!(
        session.get_value(new_model, new_p),
        Err(ModelAccessError::StaleModel)
    );
    assert_eq!(check(&mut session), CheckStatus::Sat);
    assert_eq!(
        session.get_value(session.current_model_handle().unwrap(), new_p),
        Err(ModelAccessError::Input(SessionError::Term(
            TermError::StaleHandle
        )))
    );
}

#[test]
fn textual_check_request_consumes_exact_admitted_capture() {
    let mut session = Session::new();
    let mut reader = SExprReader::new("native-adapter.smt2");
    reader.feed(b"(check-sat)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("expected command")
    };
    let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
    let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind else {
        panic!("expected prepared check")
    };
    let generation = prepared.snapshot().unwrap().generation();
    assert_eq!(session.check_prepared(prepared), Ok(CheckStatus::Sat));
    assert_eq!(session.query_generation(), generation);
    assert!(session.current_model_handle().is_some());
}

fn finite_ground_patterns() -> Vec<u8> {
    let mut reached = [false; 16];
    for size in 1usize..=4 {
        for a in 0..size {
            for b in 0..size {
                for table in 0..size.pow(size as u32) {
                    let mut quotient = table;
                    let mut f = vec![0; size];
                    for output in &mut f {
                        *output = quotient % size;
                        quotient /= size;
                    }
                    let atoms = [a == b, f[a] == f[b], f[a] == a, f[b] == b];
                    let mut pattern = 0;
                    for (index, atom) in atoms.into_iter().enumerate() {
                        if atom {
                            pattern |= 1 << index;
                        }
                    }
                    reached[pattern] = true;
                }
            }
        }
    }
    reached
        .into_iter()
        .enumerate()
        .filter_map(|(pattern, reached)| reached.then_some(pattern as u8))
        .collect()
}

fn finite_ground_oracle(mask: u16, patterns: &[u8]) -> bool {
    patterns.iter().any(|pattern| {
        (0..4).all(|index| {
            let atom = pattern & (1 << index) != 0;
            let positive = mask & (1 << (2 * index)) != 0;
            let negative = mask & (1 << (2 * index + 1)) != 0;
            (!positive || atom) && (!negative || !atom)
        })
    })
}

#[test]
fn small_finite_ground_oracle_agrees_with_public_checks() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a_decl = session.declare("a", &[], u).unwrap();
    let b_decl = session.declare("b", &[], u).unwrap();
    let f = session.declare("f", &[u], u).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let fa = session.apply(f, &[a]).unwrap();
    let fb = session.apply(f, &[b]).unwrap();
    let atoms = [
        equal(&mut session, a, b),
        equal(&mut session, fa, fb),
        equal(&mut session, fa, a),
        equal(&mut session, fb, b),
    ];
    let patterns = finite_ground_patterns();
    assert!(finite_ground_oracle(166, &patterns));
    for mask in 0..=255 {
        session.push(1).unwrap();
        for (index, &atom) in atoms.iter().enumerate() {
            if mask & (1 << (2 * index)) != 0 {
                session.assert(atom, None).unwrap();
            }
            if mask & (1 << (2 * index + 1)) != 0 {
                let negated = session.construct(Operator::Not, &[atom]).unwrap();
                session.assert(negated, None).unwrap();
            }
        }
        let expected = if finite_ground_oracle(mask, &patterns) {
            CheckStatus::Sat
        } else {
            CheckStatus::Unsat
        };
        assert_eq!(check(&mut session), expected, "mask {mask}");
        session.pop(1).unwrap();
    }
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_boolean_unsat_commits_and_following_sat_remains_usable() {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    session.assert(p, None).unwrap();
    session.push(1).unwrap();
    let negated = session.construct(Operator::Not, &[p]).unwrap();
    session.assert(negated, None).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert!(session.current_model_handle().is_none());
    session.pop(1).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let model = session.current_model_handle().unwrap();
    assert_eq!(session.get_value(model, p).unwrap().as_bool(), Some(true));
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_euf_and_temporary_assumption_unsat_commit() {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let u = session.declare_sort("U").unwrap();
    let a_decl = session.declare("a", &[], u).unwrap();
    let b_decl = session.declare("b", &[], u).unwrap();
    let f = session.declare("f", &[u], u).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let fa = session.apply(f, &[a]).unwrap();
    let fb = session.apply(f, &[b]).unwrap();
    let ab = equal(&mut session, a, b);
    let different = distinct(&mut session, fa, fb);
    session.assert(ab, None).unwrap();
    session.assert(different, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
    assert!(session.current_model_handle().is_none());

    session.reset_assertions().unwrap();
    let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    assert_eq!(
        session
            .check(&[p, p, not_p], CheckLimits::default())
            .unwrap(),
        CheckStatus::Unsat
    );
    assert_eq!(
        session.check(&[p], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session
            .get_value(session.current_model_handle().unwrap(), p)
            .unwrap()
            .as_bool(),
        Some(true)
    );
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_textual_defined_assumptions_use_admitted_capture() {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let script = b"(declare-const p Bool)(declare-const q Bool)(define-fun compound () Bool (and p q))(define-fun constant () Bool true)(check-sat-assuming (compound compound (not compound) (not constant)))(check-sat-assuming ((not constant)))(check-sat-assuming (compound))(exit)";
    let mut reader = SExprReader::new("enabled-native.smt2");
    reader.feed(script).unwrap();
    reader.finish();
    let mut statuses = Vec::new();
    loop {
        let form = match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => panic!("finished reader needs input"),
        };
        match execute(&mut session, form, CheckLimits::default())
            .unwrap()
            .kind
        {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                let snapshot = prepared.snapshot().unwrap();
                assert!((0..snapshot.assumptions().len())
                    .all(|ordinal| snapshot.assumption_source(ordinal).is_some()));
                statuses.push(session.check_prepared(prepared).unwrap());
            }
            CommandOutcomeKind::Request(CommandRequest::Exit) => break,
            _ => {}
        }
    }
    assert_eq!(
        statuses,
        [CheckStatus::Unsat, CheckStatus::Unsat, CheckStatus::Sat]
    );
}

#[test]
fn totalization_covers_unused_sort_constant_function_and_boolean_uf() {
    let mut session = Session::new();
    let sort = session.declare_sort("Unused").unwrap();
    let constant = session.declare("unused-c", &[], sort).unwrap();
    let function = session.declare("unused-f", &[sort], sort).unwrap();
    let predicate = session
        .declare("unused-p", &[sort], session.bool_sort())
        .unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let handle = session.current_model_handle().unwrap();
    let constant = session.apply(constant, &[]).unwrap();
    let application = session.apply(function, &[constant]).unwrap();
    let atom = session.apply(predicate, &[constant]).unwrap();
    let value = session.get_value(handle, constant).unwrap();
    assert_eq!(value.sort(), sort);
    assert_eq!(session.get_value(handle, application).unwrap(), value);
    assert_eq!(
        session.get_value(handle, atom).unwrap().as_bool(),
        Some(false)
    );
    assert!(!session.serialize_value(handle, value).unwrap().is_empty());
    let text = session.serialize_model(handle).unwrap();
    for name in ["unused-c", "unused-f", "unused-p"] {
        assert_eq!(text.matches(&format!("(define-fun |{name}| ")).count(), 1);
    }
}

#[test]
fn sat_handle_exists_only_for_prebuilt_certified_model() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let p = session.declare("p", &[], boolean).unwrap();
    let p = session.apply(p, &[]).unwrap();
    session.assert(p, None).unwrap();
    assert!(session.current_model_handle().is_none());
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let handle = session.current_model_handle().unwrap();
    assert_eq!(session.get_value(handle, p).unwrap().as_bool(), Some(true));
    assert_eq!(
        session.serialize_model(handle).unwrap(),
        "(\n  (define-fun |p| () Bool true)\n)"
    );
    session.push(1).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    session.assert(not_p, None).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Unsat);
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.serialize_model(handle),
        Err(ModelAccessError::StaleModel)
    );
    session.pop(1).unwrap();
    assert_eq!(check(&mut session), CheckStatus::Sat);
    let handle = session.current_model_handle().unwrap();
    assert!(session.serialize_model(handle).is_ok());
}

#[test]
fn status_and_statistics_retire_and_recover_together() {
    let modes = [
        axiom_smt::query::ProofMode::Disabled,
        #[cfg(feature = "proofs")]
        axiom_smt::query::ProofMode::Enabled,
    ];
    for mode in modes {
        let mut session = Session::try_with_config(axiom_smt::query::SessionConfig {
            proof_mode: mode,
            ..axiom_smt::query::SessionConfig::default()
        })
        .unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        session.assert(p, None).unwrap();
        assert_eq!(check(&mut session), CheckStatus::Sat);
        let handle = session.current_model_handle().unwrap();
        let statistics = session.check_stats().unwrap().to_string();

        let invalid = session.bool_const(true).unwrap();
        assert_eq!(
            session.check(&[invalid], CheckLimits::default()),
            Err(CheckError::Input(SessionError::InvalidAssumption(invalid))),
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(session.check_stats().unwrap().to_string(), statistics);
        assert_eq!(session.get_value(handle, p).unwrap().as_bool(), Some(true));

        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let stopped = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(session.check_stats().unwrap().to_string(), statistics);
        assert_eq!(session.current_model_handle(), Some(handle));
        let expected = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled));
        assert!(!session.is_unusable());
        assert_eq!(session.check_prepared(stopped), Ok(expected));
        assert_eq!(session.check_status(), Some(expected));
        assert!(session.check_stats().is_some());
        assert!(session.current_model_handle().is_none());

        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let ready = session
            .prepare_controlled_query(&[not_p], CheckLimits::default())
            .unwrap();
        assert_eq!(session.check_status(), Some(expected));
        assert!(session.check_stats().is_some());
        assert_eq!(session.check_prepared(ready), Ok(CheckStatus::Unsat));
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
        assert!(session.check_stats().is_some());
        assert!(session.current_model_handle().is_none());

        assert_eq!(check(&mut session), CheckStatus::Sat);
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert!(session.check_stats().is_some());
        let current = session.current_model_handle().unwrap();
        assert_eq!(session.get_value(current, p).unwrap().as_bool(), Some(true));
        assert_eq!(
            session.get_value(handle, p),
            Err(ModelAccessError::StaleModel)
        );
    }
}
