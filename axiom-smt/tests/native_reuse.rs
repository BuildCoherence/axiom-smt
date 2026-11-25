use std::time::Duration;

use axiom_smt::check_control::StopReason;
use axiom_smt::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
use axiom_smt::session::{
    CheckError, CheckStatus, ModelAccessError, Session, SessionError, UnknownReason,
};
use axiom_smt::term::{Operator, Term};

#[path = "support/qf_uf.rs"]
mod qf_uf;

fn atoms(mode: ProofMode) -> (Session, Term, Term) {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: mode,
        ..SessionConfig::default()
    })
    .unwrap();
    let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
    let gate_decl = session.declare("gate", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let gate = session.apply(gate_decl, &[]).unwrap();
    (session, p, gate)
}

fn repeat_and_recover(mode: ProofMode) {
    let (mut session, p, gate) = atoms(mode);
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    assert_eq!(
        session.check(&[p, gate], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let first = session.current_model_handle().unwrap();
    assert_eq!(session.get_value(first, p).unwrap().as_bool(), Some(true));

    assert_eq!(
        session.check(&[p], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let second = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(first, p),
        Err(ModelAccessError::StaleModel)
    );
    assert_eq!(session.get_value(second, p).unwrap().as_bool(), Some(true));

    assert_eq!(
        session.check(&[not_p], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let incompatible = session.current_model_handle().unwrap();
    assert_eq!(
        session.get_value(incompatible, p).unwrap().as_bool(),
        Some(false)
    );
    let (mut fresh, fresh_p, _) = atoms(mode);
    let fresh_not_p = fresh.construct(Operator::Not, &[fresh_p]).unwrap();
    assert_eq!(
        fresh.check(&[fresh_not_p], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    assert_eq!(
        fresh
            .get_value(fresh.current_model_handle().unwrap(), fresh_p)
            .unwrap()
            .as_bool(),
        Some(false)
    );

    let invalid = session.bool_const(true).unwrap();
    assert_eq!(
        session.check(&[invalid], CheckLimits::default()),
        Err(CheckError::Input(SessionError::InvalidAssumption(invalid)))
    );
    assert_eq!(
        session.get_value(incompatible, p).unwrap().as_bool(),
        Some(false)
    );

    let cancellation = CancellationToken::new();
    cancellation.cancel();
    assert_eq!(
        session.check(
            &[],
            CheckLimits {
                cancellation: Some(cancellation),
                ..CheckLimits::default()
            }
        ),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    );
    assert!(!session.is_unusable());
    assert_eq!(
        session.check(
            &[],
            CheckLimits {
                timeout: Some(Duration::ZERO),
                ..CheckLimits::default()
            }
        ),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::TimedOut
        )))
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );

    let before_mutation = session.current_model_handle().unwrap();
    session.push(1).unwrap();
    session.assert(p, None).unwrap();
    assert_eq!(
        session.get_value(before_mutation, p),
        Err(ModelAccessError::StaleModel)
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session.reset_assertions().unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session
        .reset_with_config(SessionConfig {
            proof_mode: mode,
            ..SessionConfig::default()
        })
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
}

fn compound_qf_uf() -> (Session, Term, Vec<Term>) {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let v = session.declare_sort("V").unwrap();
    let w = session.declare_sort("W").unwrap();
    let constant = |session: &mut Session, name, sort| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    };
    let a = constant(&mut session, "a", u);
    let b = constant(&mut session, "b", u);
    let c = constant(&mut session, "c", u);
    let x = constant(&mut session, "x", u);
    let d = constant(&mut session, "d", v);
    let e = constant(&mut session, "e", v);
    let y = constant(&mut session, "y", v);
    let z = constant(&mut session, "z", v);
    let u0 = constant(&mut session, "u0", w);
    let u1 = constant(&mut session, "u1", w);
    let bool_sort = session.bool_sort();
    let guard = constant(&mut session, "guard", bool_sort);
    let h = session.declare("h", &[bool_sort], w).unwrap();
    let h_guard = session.apply(h, &[guard]).unwrap();
    let choice = session.construct(Operator::Ite, &[guard, u0, u1]).unwrap();

    let distinct = session.construct(Operator::Distinct, &[a, b, c]).unwrap();
    let xa = session.construct(Operator::Equal, &[x, a]).unwrap();
    let xb = session.construct(Operator::Equal, &[x, b]).unwrap();
    let xc = session.construct(Operator::Equal, &[x, c]).unwrap();
    let x_choice = session.construct(Operator::Or, &[xa, xb, xc]).unwrap();
    let dy = session.construct(Operator::Equal, &[d, y]).unwrap();
    let ye = session.construct(Operator::Equal, &[y, e]).unwrap();
    let dz = session.construct(Operator::Equal, &[d, z]).unwrap();
    let ze = session.construct(Operator::Equal, &[z, e]).unwrap();
    let left = session.construct(Operator::And, &[dy, ye]).unwrap();
    let right = session.construct(Operator::And, &[dz, ze]).unwrap();
    let diamond = session.construct(Operator::Or, &[left, right]).unwrap();
    let ite_definition = session
        .construct(Operator::Equal, &[h_guard, choice])
        .unwrap();
    let assertions = [distinct, x_choice, diamond, ite_definition, distinct];
    for &assertion in &assertions {
        session.assert(assertion, None).unwrap();
    }
    (session, guard, assertions.to_vec())
}

#[test]
fn reconstructed_qf_uf_candidate_matches_fresh_original_query() {
    let (mut reused, reused_guard, reused_assertions) = compound_qf_uf();
    let (mut fresh, fresh_guard, fresh_assertions) = compound_qf_uf();
    assert_eq!(
        reused.check(&[reused_guard], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    assert_eq!(
        fresh.check(&[fresh_guard], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    for (session, guard, assertions) in [
        (&reused, reused_guard, &reused_assertions),
        (&fresh, fresh_guard, &fresh_assertions),
    ] {
        let model = session.current_model_handle().unwrap();
        assert_eq!(
            session.get_value(model, guard).unwrap().as_bool(),
            Some(true)
        );
        for &assertion in assertions {
            assert_eq!(
                session.get_value(model, assertion).unwrap().as_bool(),
                Some(true)
            );
        }
        let stats = session.check_stats().unwrap().to_string();
        // BIND-INCUF-1: default now takes the checked route; symmetry follows the certify build.
        assert_eq!(qf_uf::stat(&stats, "symmetry-clauses"), 0);
        assert!(qf_uf::stat(&stats, "learned-equalities") > 0);
    }
}

fn apply_qf_uf_script(session: &mut Session, source: &str) {
    for form in qf_uf::forms(source) {
        let outcome = axiom_smt::command::execute_with_reset_config(
            session,
            form,
            CheckLimits::default(),
            session.config(),
        )
        .unwrap();
        assert!(matches!(
            outcome.kind,
            axiom_smt::command::CommandOutcomeKind::Applied(_)
        ));
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum OriginalValue {
    Bool(bool),
    Abstract(axiom_smt::session::Value),
}

fn evaluate_original_qf_uf(
    session: &Session,
    model: axiom_smt::session::ModelHandle,
    term: Term,
    values: &mut std::collections::HashMap<Term, OriginalValue>,
    applications: &mut std::collections::HashMap<
        (axiom_smt::term::Declaration, Vec<OriginalValue>),
        OriginalValue,
    >,
) -> OriginalValue {
    if let Some(&value) = values.get(&term) {
        return value;
    }
    let node = session.term(term).unwrap();
    let arguments = node
        .arguments()
        .map(|child| evaluate_original_qf_uf(session, model, child, values, applications))
        .collect::<Vec<_>>();
    let reported = session.get_value(model, term).unwrap();
    assert_eq!(reported.sort(), node.sort);
    let reported = reported
        .as_bool()
        .map(OriginalValue::Bool)
        .unwrap_or(OriginalValue::Abstract(reported));
    let boolean = |value| {
        let OriginalValue::Bool(value) = value else {
            panic!("expected Boolean: {value:?}");
        };
        value
    };
    let expected = match node.operator {
        Operator::BitVector(_) => unreachable!("QF_UF fixture"),
        Operator::BoolConst(value) => OriginalValue::Bool(value),
        Operator::Apply(declaration) => {
            let prior = applications
                .entry((declaration, arguments))
                .or_insert(reported);
            assert_eq!(
                reported, *prior,
                "inconsistent function application {term:?}"
            );
            reported
        }
        Operator::Equal => OriginalValue::Bool(arguments.windows(2).all(|a| a[0] == a[1])),
        Operator::Distinct => OriginalValue::Bool(
            arguments
                .iter()
                .enumerate()
                .all(|(index, value)| !arguments[..index].contains(value)),
        ),
        Operator::Not => OriginalValue::Bool(!boolean(arguments[0])),
        Operator::And => OriginalValue::Bool(arguments.iter().all(|&a| boolean(a))),
        Operator::Or => OriginalValue::Bool(arguments.iter().any(|&a| boolean(a))),
        Operator::Implies => OriginalValue::Bool(!boolean(arguments[0]) || boolean(arguments[1])),
        Operator::Xor => OriginalValue::Bool(boolean(arguments[0]) != boolean(arguments[1])),
        Operator::Ite => arguments[if boolean(arguments[0]) { 1 } else { 2 }],
    };
    assert_eq!(reported, expected, "original term {term:?}");
    values.insert(term, expected);
    expected
}

fn check_original_qf_uf(session: &mut Session, transition: &qf_uf::Transition) -> CheckStatus {
    use axiom_smt::session::QueryAssumption;

    let sources = transition
        .assumptions
        .iter()
        .map(|source| {
            axiom_smt::elaboration::elaborate(session, qf_uf::forms(source).remove(0)).unwrap()
        })
        .collect::<Vec<_>>();
    let assumptions = sources
        .iter()
        .zip(transition.assumptions)
        .map(|(source, name)| {
            if name.contains("chosen") {
                QueryAssumption::Textual(source)
            } else {
                QueryAssumption::Native(source.term)
            }
        })
        .collect::<Vec<_>>();
    let originals = session.assertions().cloned().collect::<Vec<_>>();
    assert_eq!(originals.len(), transition.assertions.len());
    let prepared = session
        .prepare_controlled_query_inputs(&assumptions, CheckLimits::default())
        .unwrap();
    let snapshot = prepared.snapshot().unwrap().clone();
    assert_eq!(snapshot.assertions(), originals);
    assert_eq!(snapshot.assumptions().len(), sources.len());
    for (ordinal, source) in sources.iter().enumerate() {
        assert_eq!(snapshot.assumptions()[ordinal].term, source.term);
        assert_eq!(
            snapshot.assumption_source(ordinal),
            transition.assumptions[ordinal]
                .contains("chosen")
                .then_some(source)
        );
    }
    let ids = originals
        .iter()
        .map(|assertion| assertion.id)
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(ids.len(), originals.len());
    for assertion in &originals {
        assert_eq!(snapshot.assertion_source(assertion.id), assertion.source());
    }
    let status = session
        .check_prepared(prepared)
        .unwrap_or_else(|error| panic!("assumptions {:?}: {error:?}", transition.assumptions));
    assert_eq!(
        status,
        if transition.status == "sat" {
            CheckStatus::Sat
        } else {
            CheckStatus::Unsat
        },
        "assumptions {:?}; mutation {}",
        transition.assumptions,
        transition.mutation
    );
    let stats = session.check_stats().unwrap().to_string();
    if session.config().proof_mode == ProofMode::Disabled {
        qf_uf::assert_passes(&stats, transition);
    } else {
        assert!(!stats.contains(":symmetry-clauses"), "{stats}");
        assert!(!stats.contains(":learned-equalities"), "{stats}");
    }
    assert_eq!(snapshot.assertions(), originals);
    assert_eq!(session.assertions().cloned().collect::<Vec<_>>(), originals);
    if status == CheckStatus::Sat {
        let model = session.current_model_handle().unwrap();
        let mut values = std::collections::HashMap::new();
        let mut applications = std::collections::HashMap::new();
        for term in originals
            .iter()
            .map(|assertion| assertion.term)
            .chain(sources.iter().map(|source| source.term))
        {
            assert_eq!(
                evaluate_original_qf_uf(session, model, term, &mut values, &mut applications),
                OriginalValue::Bool(true),
                "original assertion or assumption {term:?}"
            );
        }
    } else {
        assert_eq!(session.current_model_handle(), None);
    }
    status
}

fn qf_uf_transitions_match_fresh(mode: ProofMode) {
    let config = SessionConfig {
        proof_mode: mode,
        ..SessionConfig::default()
    };
    let mut reused = Session::try_with_config(config).unwrap();
    let mut previous_model = None;
    let mut prior_ids = std::collections::HashSet::new();
    let mut retired_ids = std::collections::HashSet::new();
    for (index, transition) in qf_uf::transitions().iter().enumerate() {
        apply_qf_uf_script(&mut reused, &transition.mutation);
        let live_ids = reused
            .assertions()
            .map(|assertion| assertion.id)
            .collect::<std::collections::HashSet<_>>();
        retired_ids.extend(prior_ids.difference(&live_ids).copied());
        assert!(live_ids.is_disjoint(&retired_ids), "{index}");
        prior_ids = live_ids;
        let status = check_original_qf_uf(&mut reused, transition);
        let mut fresh = Session::try_with_config(config).unwrap();
        apply_qf_uf_script(&mut fresh, &transition.fresh_script());
        assert_eq!(
            status,
            check_original_qf_uf(&mut fresh, transition),
            "{index}"
        );
        assert_eq!(
            status,
            if transition.status == "sat" {
                CheckStatus::Sat
            } else {
                CheckStatus::Unsat
            },
            "{index}"
        );
        if let Some(model) = previous_model {
            assert_eq!(
                reused.serialize_model(model),
                Err(ModelAccessError::StaleModel)
            );
        }
        previous_model = reused.current_model_handle();
    }
}

#[test]
fn preprocessed_qf_uf_matches_fresh_across_assumption_pop_and_reset() {
    qf_uf_transitions_match_fresh(ProofMode::Disabled);
}

#[cfg(feature = "proofs")]
#[test]
fn preprocessed_qf_uf_proof_mode_preserves_original_identity_and_models() {
    qf_uf_transitions_match_fresh(ProofMode::Enabled);
}

#[test]
fn public_reuse_and_recovery_without_proofs() {
    repeat_and_recover(ProofMode::Disabled);
}

#[cfg(feature = "proofs")]
#[test]
fn public_reuse_and_recovery_with_proofs() {
    repeat_and_recover(ProofMode::Enabled);
}
