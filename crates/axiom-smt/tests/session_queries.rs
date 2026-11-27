use std::time::Duration;

use axiom_smt::check_control::StopReason;
use axiom_smt::definition::{define_fun, TemplateOperator};
use axiom_smt::query::{CancellationToken, CheckLimits, Logic, ProofMode, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{Session, SessionError};
use axiom_smt::term::{Operator, TermError};

fn define(session: &mut Session, source: &str) -> axiom_smt::definition::DefinitionId {
    let mut reader = SExprReader::new("capture.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("expected definition form");
    };
    define_fun(session, form).unwrap()
}

#[test]
fn empty_query_owns_ordered_live_signature_and_definition_after_session_drop() {
    let mut session = Session::new();
    let base = session.declare_sort("Base").unwrap();
    let constant = session.declare("constant", &[], base).unwrap();
    session.push(1).unwrap();
    let inner = session.declare_sort("Inner").unwrap();
    let function = session
        .declare("function", &[base, inner], session.bool_sort())
        .unwrap();
    let nullary = session
        .declare("nullary", &[], session.bool_sort())
        .unwrap();
    let definition = define(
        &mut session,
        "(define-fun alias ((x Base)) Base (ite true x constant))",
    );
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(snapshot.sort(session.bool_sort()).unwrap().name, None);
    assert!(snapshot.assertions().is_empty());
    assert!(snapshot.assumptions().is_empty());
    assert_eq!(
        snapshot
            .live_sorts()
            .map(|(sort, _)| sort)
            .collect::<Vec<_>>(),
        [base, inner]
    );
    assert_eq!(
        snapshot
            .live_declarations()
            .map(|(declaration, _)| declaration)
            .collect::<Vec<_>>(),
        [constant, function, nullary]
    );
    assert_eq!(
        snapshot
            .live_definitions()
            .map(|item| item.id)
            .collect::<Vec<_>>(),
        [definition]
    );
    assert_eq!(snapshot.declaration(nullary).unwrap().arguments, []);
    assert_eq!(
        snapshot.declaration(function).unwrap().arguments,
        [base, inner]
    );
    assert_eq!(
        snapshot.definition(definition).unwrap().parameters[0].sort,
        base
    );
    assert!(snapshot.term(session.bool_const(true).unwrap()).is_none());
    session.ensure_current_query(&snapshot).unwrap();
    drop(session);
    assert_eq!(snapshot.sort(inner).unwrap().name.as_deref(), Some("Inner"));
    assert_eq!(snapshot.live_declarations().count(), 3);
    assert_eq!(snapshot.definition(definition).unwrap().name, "alias");
    assert_eq!(
        snapshot
            .definition(definition)
            .unwrap()
            .original
            .span
            .source
            .as_ref(),
        "capture.smt2"
    );
    assert!(snapshot
        .definition(definition)
        .unwrap()
        .template
        .nodes
        .iter()
        .any(|node| {
            node.operator == TemplateOperator::Declaration(constant)
                && snapshot.declaration(constant).unwrap().result == node.sort
        }));
}

#[test]
fn live_inventory_retires_handles_and_preserves_old_captures() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let first_sort = session.declare_sort("S").unwrap();
    let first_declaration = session.declare("c", &[], first_sort).unwrap();
    let first_definition = define(&mut session, "(define-fun d () S c)");
    let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.pop(1).unwrap();
    assert_eq!(
        session.sort_name(first_sort),
        Err(SessionError::RetiredSort)
    );
    assert_eq!(
        session.declaration(first_declaration).err(),
        Some(SessionError::RetiredDeclaration)
    );
    assert_eq!(
        session.definition(first_definition).err(),
        Some(SessionError::RetiredDefinition)
    );

    session.push(1).unwrap();
    let second_sort = session.declare_sort("S").unwrap();
    let second_declaration = session.declare("c", &[], second_sort).unwrap();
    let second_definition = define(&mut session, "(define-fun d () S c)");
    let second = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_ne!(first_sort, second_sort);
    assert_ne!(first_declaration, second_declaration);
    assert_ne!(first_definition, second_definition);
    assert_eq!(
        second.live_sorts().map(|(id, _)| id).collect::<Vec<_>>(),
        [second_sort]
    );
    assert_eq!(
        second
            .live_declarations()
            .map(|(id, _)| id)
            .collect::<Vec<_>>(),
        [second_declaration]
    );
    assert_eq!(
        second
            .live_definitions()
            .map(|item| item.id)
            .collect::<Vec<_>>(),
        [second_definition]
    );
    assert!(second.sort(first_sort).is_none());
    assert!(second.declaration(first_declaration).is_none());
    assert!(second.definition(first_definition).is_none());
    assert_eq!(first.sort(first_sort).unwrap().name.as_deref(), Some("S"));
    assert_eq!(first.definition(first_definition).unwrap().name, "d");

    let mut foreign = Session::new();
    let foreign_sort = foreign.declare_sort("S").unwrap();
    let foreign_declaration = foreign.declare("c", &[], foreign_sort).unwrap();
    assert_eq!(
        session.sort_name(foreign_sort),
        Err(SessionError::Term(TermError::ForeignContext))
    );
    assert_eq!(
        session.declaration(foreign_declaration).err(),
        Some(SessionError::Term(TermError::ForeignContext))
    );
    assert!(second.sort(foreign_sort).is_none());
    assert!(second.declaration(foreign_declaration).is_none());

    session.reset().unwrap();
    assert_eq!(
        session.sort_name(second_sort),
        Err(SessionError::Term(TermError::StaleHandle))
    );
    assert_eq!(
        session.declaration(second_declaration).err(),
        Some(SessionError::Term(TermError::StaleHandle))
    );
    let after_reset = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(after_reset.sort(session.bool_sort()).unwrap().name, None);
    assert_eq!(after_reset.live_sorts().count(), 0);
    assert_eq!(after_reset.live_declarations().count(), 0);
    assert_eq!(after_reset.live_definitions().count(), 0);
    assert!(after_reset.definition(second_definition).is_none());
    drop(session);
    assert_eq!(second.declaration(second_declaration).unwrap().name, "c");
    assert_eq!(
        second.definition(second_definition).unwrap().result,
        second_sort
    );
}

#[test]
fn snapshots_own_transitive_support_after_scope_retirement_and_full_reset() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let sort = session.declare_sort("S").unwrap();
    let constant = session.declare("c", &[], sort).unwrap();
    let predicate = session.declare("p", &[sort], session.bool_sort()).unwrap();
    let c = session.apply(constant, &[]).unwrap();
    let p = session.apply(predicate, &[c]).unwrap();
    let assertion_id = session.assert(p, Some("original".into())).unwrap();
    let token = CancellationToken::new();
    let snapshot_a = session
        .prepare_query(
            &[],
            CheckLimits {
                timeout: Some(Duration::from_millis(37)),
                cancellation: Some(token.clone()),
            },
        )
        .unwrap();
    assert_eq!(snapshot_a.assertions()[0].id, assertion_id);
    assert_eq!(snapshot_a.assertions()[0].term, p);
    assert_eq!(snapshot_a.sort(sort).unwrap().name.as_deref(), Some("S"));
    assert_eq!(snapshot_a.declaration(constant).unwrap().name, "c");
    assert_eq!(snapshot_a.declaration(predicate).unwrap().arguments, [sort]);
    assert_eq!(snapshot_a.term(p).unwrap().arguments, [c]);
    assert_eq!(
        snapshot_a.term(c).unwrap().operator,
        Operator::Apply(constant)
    );
    assert_eq!(snapshot_a.limits().timeout, Some(Duration::from_millis(37)));
    assert!(!snapshot_a
        .limits()
        .cancellation
        .as_ref()
        .unwrap()
        .is_cancelled());
    session.ensure_current_query(&snapshot_a).unwrap();

    session.pop(1).unwrap();
    assert_eq!(
        session.ensure_current_query(&snapshot_a),
        Err(SessionError::StaleQuery)
    );
    assert_eq!(
        session.assert(p, None),
        Err(SessionError::RetiredDeclaration)
    );
    let snapshot_b = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot_b.assertions().is_empty());
    assert!(snapshot_b.term(p).is_none());
    assert_eq!(snapshot_a.assertions()[0].id, assertion_id);
    assert_eq!(snapshot_a.term(c).unwrap().sort, sort);
    assert_eq!(
        session.ensure_current_query(&snapshot_a),
        Err(SessionError::StaleQuery)
    );
    session.ensure_current_query(&snapshot_b).unwrap();

    token.cancel();
    assert!(snapshot_a
        .limits()
        .cancellation
        .as_ref()
        .unwrap()
        .is_cancelled());
    session.reset().unwrap();
    assert_eq!(
        session.ensure_current_query(&snapshot_b),
        Err(SessionError::StaleQuery)
    );
    assert_eq!(
        session.term_sort(p),
        Err(SessionError::Term(TermError::StaleHandle))
    );
    assert_eq!(
        snapshot_a.declaration(predicate).unwrap().result,
        snapshot_a.term(p).unwrap().sort
    );
    drop(session);
    assert_eq!(snapshot_a.declaration(constant).unwrap().name, "c");
    assert_eq!(snapshot_a.term(p).unwrap().arguments, [c]);
}

#[test]
fn assumptions_are_ordered_temporary_literals_and_failed_preparation_is_atomic() {
    let mut session = Session::new();
    let p_declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_declaration, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let assertion_id = session.assert(truth, None).unwrap();
    let before = session.query_generation();
    assert_eq!(
        session
            .prepare_query(&[p, truth], CheckLimits::default())
            .unwrap_err(),
        SessionError::InvalidAssumption(truth)
    );
    assert_eq!(session.query_generation(), before);
    assert_eq!(
        session.assertions().map(|a| a.id).collect::<Vec<_>>(),
        vec![assertion_id]
    );

    let snapshot = session
        .prepare_query(&[p, not_p, p], CheckLimits::default())
        .unwrap();
    assert_eq!(
        snapshot
            .assumptions()
            .iter()
            .map(|a| a.term)
            .collect::<Vec<_>>(),
        [p, not_p, p]
    );
    assert_eq!(
        snapshot
            .assumptions()
            .iter()
            .map(|a| a.negated)
            .collect::<Vec<_>>(),
        [false, true, false]
    );
    assert!(snapshot.assumptions().iter().all(|a| a.atom == p));
    assert_eq!(snapshot.assertions().len(), 1);
    assert_eq!(session.stats().active_assertions, 1);

    let baseline = session.query_generation();
    let nested = session.construct(Operator::Not, &[not_p]).unwrap();
    let after_construct = session.query_generation();
    assert_eq!(after_construct, baseline);
    session.ensure_current_query(&snapshot).unwrap();
    assert_eq!(
        session
            .prepare_query(&[nested], CheckLimits::default())
            .unwrap_err(),
        SessionError::InvalidAssumption(nested)
    );
    assert_eq!(session.query_generation(), after_construct);
    let empty = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(empty.assumptions().is_empty());
    assert_eq!(empty.assertions().len(), 1);
    assert_eq!(
        session.ensure_current_query(&snapshot),
        Err(SessionError::StaleQuery)
    );
    session.ensure_current_query(&empty).unwrap();
    session.push(0).unwrap();
    session.pop(0).unwrap();
    session.ensure_current_query(&empty).unwrap();
    session
        .declare("another", &[], session.bool_sort())
        .unwrap();
    assert_eq!(
        session.ensure_current_query(&empty),
        Err(SessionError::StaleQuery)
    );
}

#[test]
fn reset_assertions_retires_all_user_declarations_but_preserves_config_and_storage() {
    let config = SessionConfig {
        logic: Logic::QfUf,
        proof_mode: ProofMode::Disabled,
    };
    let mut session = Session::try_with_config(config).unwrap();
    let original_bool = session.bool_sort();
    let pure = session.bool_const(true).unwrap();
    let base_sort = session.declare_sort("Base").unwrap();
    let base_declaration = session.declare("base", &[], base_sort).unwrap();
    let base_term = session.apply(base_declaration, &[]).unwrap();
    let first_id = session.assert(pure, None).unwrap();
    session.push(1).unwrap();
    let inner = session.declare("inner", &[], original_bool).unwrap();
    let inner_term = session.apply(inner, &[]).unwrap();
    session.assert(inner_term, None).unwrap();
    let before_storage = session.stats().storage;
    session.reset_assertions().unwrap();
    assert_eq!(session.config(), config);
    assert_eq!(session.bool_sort(), original_bool);
    assert_eq!(session.term_sort(pure).unwrap(), original_bool);
    assert_eq!(session.stats().scopes, 1);
    assert_eq!(session.stats().active_assertions, 0);
    assert_eq!(session.stats().active_declarations, 0);
    assert_eq!(session.stats().storage, before_storage);
    assert!(session.assertion(first_id).is_none());
    assert_eq!(
        session.lookup_sort("Base"),
        Err(SessionError::UnknownSort("Base".into()))
    );
    assert_eq!(session.sort_name(base_sort), Err(SessionError::RetiredSort));
    assert_eq!(
        session.assert(base_term, None),
        Err(SessionError::RetiredSort)
    );
    assert_eq!(
        session.assert(inner_term, None),
        Err(SessionError::RetiredDeclaration)
    );
    let second_id = session.assert(pure, None).unwrap();
    assert_ne!(first_id, second_id);
    let replacement = session.declare_sort("Base").unwrap();
    assert_ne!(base_sort, replacement);

    let before_reset_bool = session.bool_sort();
    session.reset().unwrap();
    assert_eq!(session.config(), config);
    assert_ne!(session.bool_sort(), before_reset_bool);
    assert_eq!(
        session.term_sort(pure),
        Err(SessionError::Term(TermError::StaleHandle))
    );
    assert_eq!(
        session.sort_name(replacement),
        Err(SessionError::Term(TermError::StaleHandle))
    );
    assert_eq!(session.stats().storage.live_terms, 0);
    assert!(session.stats().storage.retired_terms > 0);
    let third = session.bool_const(true).unwrap();
    let third_id = session.assert(third, None).unwrap();
    assert_ne!(first_id, third_id);
    assert_ne!(second_id, third_id);
}

#[test]
fn foreign_and_retired_assumptions_and_snapshots_are_rejected() {
    let mut first = Session::new();
    let mut second = Session::new();
    let foreign_symbol = second.declare("p", &[], second.bool_sort()).unwrap();
    let foreign_term = second.apply(foreign_symbol, &[]).unwrap();
    let foreign_snapshot = second.prepare_query(&[], CheckLimits::default()).unwrap();
    let generation = first.query_generation();
    assert_eq!(
        first
            .prepare_query(&[foreign_term], CheckLimits::default())
            .unwrap_err(),
        SessionError::Term(TermError::ForeignContext)
    );
    assert_eq!(first.query_generation(), generation);
    assert_eq!(
        first.ensure_current_query(&foreign_snapshot),
        Err(SessionError::ForeignQuery)
    );

    first.push(1).unwrap();
    let symbol = first.declare("q", &[], first.bool_sort()).unwrap();
    let term = first.apply(symbol, &[]).unwrap();
    first.pop(1).unwrap();
    let generation = first.query_generation();
    assert_eq!(
        first
            .prepare_query(&[term], CheckLimits::default())
            .unwrap_err(),
        SessionError::RetiredDeclaration
    );
    assert_eq!(first.query_generation(), generation);
}

#[test]
fn controlled_admission_stales_prior_snapshot_even_when_capture_stops() {
    let mut session = Session::new();
    let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(declaration, &[]).unwrap();
    let prior = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let prior_generation = prior.generation();
    let invalid = session.bool_const(true).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        session
            .prepare_controlled_query(
                &[p, invalid],
                CheckLimits {
                    timeout: Some(Duration::ZERO),
                    cancellation: Some(cancellation),
                },
            )
            .unwrap_err(),
        SessionError::InvalidAssumption(invalid)
    );
    assert_eq!(session.query_generation(), prior_generation);
    session.ensure_current_query(&prior).unwrap();

    let stopped = session
        .prepare_controlled_query(
            &[p],
            CheckLimits {
                timeout: Some(Duration::ZERO),
                cancellation: None,
            },
        )
        .unwrap();
    assert_eq!(stopped.stop_reason(), Some(StopReason::TimedOut));
    assert!(stopped.snapshot().is_none());
    session.ensure_current_prepared_check(&stopped).unwrap();
    assert_eq!(
        session.ensure_current_query(&prior),
        Err(SessionError::StaleQuery)
    );
    let foreign = Session::new();
    assert_eq!(
        foreign.ensure_current_prepared_check(&stopped),
        Err(SessionError::ForeignQuery)
    );
    let ready = session
        .prepare_controlled_query(&[p], CheckLimits::default())
        .unwrap();
    session.ensure_current_prepared_check(&ready).unwrap();
    assert!(ready.snapshot().is_some());
    assert_eq!(
        session.ensure_current_prepared_check(&stopped),
        Err(SessionError::StaleQuery)
    );
    session.push(1).unwrap();
    assert_eq!(
        session.ensure_current_prepared_check(&ready),
        Err(SessionError::StaleQuery)
    );
}

#[cfg(not(feature = "proofs"))]
#[test]
fn compiled_out_proofs_reject_creation_and_full_reset_atomically() {
    let proof_config = SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    };
    assert!(matches!(
        Session::try_with_config(proof_config),
        Err(SessionError::ProofsUnavailable)
    ));
    let mut session = Session::new();
    let term = session.bool_const(true).unwrap();
    let generation = session.query_generation();
    assert_eq!(
        session.reset_with_config(proof_config),
        Err(SessionError::ProofsUnavailable)
    );
    assert_eq!(session.query_generation(), generation);
    assert_eq!(session.term_sort(term).unwrap(), session.bool_sort());
}

#[cfg(feature = "proofs")]
#[test]
fn proof_capable_sessions_capture_creation_and_full_reset_modes() {
    let proof_config = SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    };
    let mut session = Session::try_with_config(proof_config).unwrap();
    let enabled = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(enabled.config().proof_mode, ProofMode::Enabled);
    session.reset_assertions().unwrap();
    let after_assertion_reset = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(
        after_assertion_reset.config().proof_mode,
        ProofMode::Enabled
    );
    session.reset().unwrap();
    let disabled = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(disabled.config().proof_mode, ProofMode::Disabled);
    assert_eq!(enabled.config().proof_mode, ProofMode::Enabled);
    assert_eq!(
        session.ensure_current_query(&enabled),
        Err(SessionError::StaleQuery)
    );
    session.reset_with_config(proof_config).unwrap();
    let enabled_again = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(enabled_again.config().proof_mode, ProofMode::Enabled);
}
