use super::*;
use crate::engine::encode::retained_continuation::{
    complete_append, complete_repeat, complete_scope_change, Fault, PopFailure, RepeatFailure,
    RetiredEngine, SearchDeficit, FAULT, OBSERVATION,
};

const HEADER: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
     (declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)\
     (declare-const y U)(declare-const p Bool)(declare-const q Bool)\
     (declare-fun r (Bool) Bool)";

const GAP: &str = "(pop 1)(push 1)(assert true)(check-sat)";

/// What the last check of a session did: its retained answer is UNSAT, or it was refused; and for
/// each held definition it renewed, the certificate steps and the clauses the renewal added.
type LastCheck = (Result<bool, RepeatFailure>, Vec<(u32, u64)>);

/// Runs the first check cold and every tail through the retained engine: a scope change where the
/// tail pops, a repeat where the tail is a bare `(check-sat)`, an append otherwise. Every retained
/// answer is compared with a cold solve, and an earlier tail that is refused fails the test.
/// `fault` is armed for the last tail only.
fn session(first: &str, tails: &[&str], fault: Option<Fault>) -> LastCheck {
    let (mut session, first, control) = prepared_script(first);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("the first check must be carried"),
    };
    later_checks(&mut session, &control, retired, tails, fault)
}

fn later_checks<'a>(
    session: &mut Session,
    control: &'a CheckControl,
    retired: RetiredEngine<'a, NoLrat>,
    tails: &[&str],
    fault: Option<Fault>,
) -> LastCheck {
    let (tail, rest) = tails.split_first().expect("a session has a later check");
    let (snapshot, _) = append_prepared(session, tail);
    OBSERVATION.with(|state| state.borrow_mut().renewed_definitions.clear());
    if rest.is_empty() {
        FAULT.with(|selected| *selected.borrow_mut() = fault);
    }
    let result = if tail.contains("(pop ") {
        match complete_scope_change(retired, &snapshot, control, &mut EngineStats::default()) {
            Ok(completed) => Ok(completed),
            Err(PopFailure::Search(error)) => Err(error),
            Err(PopFailure::Continuation(_)) => panic!("the scope change must reach search"),
        }
    } else {
        let carried = match continue_checked(
            retired.into_owner(),
            fresh(&snapshot, control),
            &snapshot,
            control,
        ) {
            Ok(carried) => carried,
            Err(_) => panic!("the append must be carried"),
        };
        if *tail == "(check-sat)" {
            complete_repeat(carried, &snapshot, control, &mut EngineStats::default())
        } else {
            complete_append(carried, &snapshot, control, &mut EngineStats::default())
        }
    };
    FAULT.with(|selected| *selected.borrow_mut() = None);
    let renewed: Vec<_> = OBSERVATION.with(|state| {
        state
            .borrow()
            .renewed_definitions
            .iter()
            .map(|&(_, steps, clauses)| (steps, clauses))
            .collect()
    });
    let completed = match result {
        Ok(completed) => completed,
        Err(error) => {
            assert!(rest.is_empty(), "an earlier check was refused: {error:?}");
            return (Err(error), renewed);
        }
    };
    let (cold, _) = solve_checked(&snapshot, control, &mut EngineStats::default());
    let unsat = match (completed.answer, cold) {
        (EngineAnswer::Sat(candidate), EngineAnswer::Sat(_)) => {
            retained_driver_model(&snapshot, candidate);
            false
        }
        (EngineAnswer::Unsat(artifacts), EngineAnswer::Unsat(_)) => {
            artifacts.validate_for(&snapshot).unwrap();
            true
        }
        _ => panic!("the retained answer differs from the cold answer"),
    };
    if rest.is_empty() {
        (Ok(unsat), renewed)
    } else {
        later_checks(session, control, completed.retired, rest, fault)
    }
}

fn last_check(first: &str, tails: &[&str]) -> LastCheck {
    session(&format!("{HEADER}{first}"), tails, None)
}

/// A Boolean argument's link is gone after the gap; the last check is UNSAT only through it.
fn retired_link(fault: Option<Fault>) -> LastCheck {
    session(
        &format!("{HEADER}(push 1)(assert (= (f (not (= a b))) x))(check-sat)"),
        &[
            GAP,
            "(pop 1)(push 1)(assert (= a b))(assert (= (f (not (= a b))) x))\
             (assert (= (f false) y))(assert (distinct x y))(check-sat)",
        ],
        fault,
    )
}

/// An ite's branch equalities are gone after the gap; the last check is UNSAT only through them.
fn retired_term_ite(fault: Option<Fault>) -> LastCheck {
    session(
        &format!("{HEADER}(push 1)(assert (= (ite p a b) x))(check-sat)"),
        &[
            GAP,
            "(pop 1)(push 1)(assert p)(assert (= (ite p a b) x))\
             (assert (distinct x a))(check-sat)",
        ],
        fault,
    )
}

#[test]
fn renewed_boolean_argument_link_decides_unsat_after_its_atom_was_retired() {
    let (result, renewed) = retired_link(None);
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, [(2, 2)]);
}

#[test]
fn renewed_boolean_argument_link_keeps_a_checked_model() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (f (not (= a b))) x))(check-sat)",
        &[
            GAP,
            "(pop 1)(push 1)(assert (= a b))(assert (= (f (not (= a b))) x))\
             (assert (= (f false) y))(check-sat)",
        ],
    );
    assert!(matches!(result, Ok(false)), "{result:?}");
    assert_eq!(renewed, [(2, 2)]);
}

#[test]
fn renewed_link_registers_the_arguments_own_literal_at_the_held_node() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (f p) x))(check-sat)",
        &[
            GAP,
            "(pop 1)(push 1)(assert (not p))(assert (= (f p) x))\
             (assert (= (f false) y))(assert (distinct x y))(check-sat)",
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, [(0, 0)]);
}

#[test]
fn supported_boolean_argument_link_is_retained_without_renewal() {
    let probe = "(assert (= a b))(assert (= (f (not (= a b))) x))\
                 (assert (= (f false) y))(assert (distinct x y))(check-sat)";
    let (result, renewed) = last_check(
        "(assert (= (f (not (= a b))) x))(check-sat)",
        &[
            &format!("(push 1){probe}"),
            &format!("(pop 1)(push 1){probe}"),
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn root_true_boolean_argument_link_is_retained_after_a_gap() {
    let probe = "(assert (= (f true) y))(assert (distinct x y))(check-sat)";
    let (result, renewed) = last_check(
        "(assert p)(assert (= (f p) x))(check-sat)",
        &[
            &format!("(push 1){probe}"),
            GAP,
            &format!("(pop 1)(push 1){probe}"),
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn link_stays_refused_when_the_literal_is_an_atom_of_another_node() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (f (not (not p))) x))(check-sat)",
        &[
            GAP,
            "(pop 1)(push 1)(assert (= (f p) y))(check-sat)",
            GAP,
            "(pop 1)(push 1)(assert (= (f p) y))(assert (= (f (not (not p))) x))\
             (assert (distinct x y))(check-sat)",
        ],
    );
    assert!(
        matches!(
            result,
            Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, [(0, 0)]);
}

#[test]
fn link_stays_refused_when_the_hub_holds_another_atom_for_the_argument() {
    let (result, renewed) = last_check(
        "(assert (= c c))(check-sat)",
        &[
            "(define-fun held () Bool (= (f (and p q)) x))(check-sat-assuming (held))",
            "(assert (= (f (and p q)) y))(check-sat)",
        ],
    );
    assert!(
        matches!(
            result,
            Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, []);
}

#[test]
fn renewed_link_is_refused_when_the_stream_does_not_cover_it() {
    let (result, renewed) = retired_link(Some(Fault::RenewalAdmission));
    assert!(
        matches!(
            result,
            Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, [(2, 2)]);
}

#[test]
fn rejected_link_renewal_is_the_certificate_failure() {
    let (result, renewed) = retired_link(Some(Fault::RenewalStep));
    assert!(
        matches!(
            result,
            Err(RepeatFailure::Execution(
                RetainedTransportError::Certificate(_)
            ))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, []);
}

#[test]
fn renewed_term_ite_decides_unsat_after_its_branch_atoms_were_retired() {
    let (result, renewed) = retired_term_ite(None);
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, [(8, 2)]);
}

#[test]
fn renewed_term_ite_is_refused_when_the_stream_does_not_cover_it() {
    let (result, renewed) = retired_term_ite(Some(Fault::RenewalAdmission));
    assert!(
        matches!(
            result,
            Err(RepeatFailure::MissingBinding(SearchDeficit::Providers))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, [(8, 2)]);
}

#[test]
fn rejected_term_ite_renewal_is_the_certificate_failure() {
    let (result, renewed) = retired_term_ite(Some(Fault::RenewalStep));
    assert!(
        matches!(
            result,
            Err(RepeatFailure::Execution(
                RetainedTransportError::Certificate(_)
            ))
        ),
        "{result:?}"
    );
    assert_eq!(renewed, []);
}

#[test]
fn supported_term_ite_is_retained_without_renewal() {
    let (result, renewed) = last_check(
        "(assert (= (ite p a b) x))(check-sat)",
        &["(push 1)(assert p)(assert (distinct x a))(check-sat)"],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn term_ite_bound_to_its_branch_is_retained_once_its_condition_has_a_literal() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (ite (= c c) a b) x))(check-sat)",
        &["(pop 1)(push 1)(assert (= (ite (= c c) a b) x))\
           (assert (distinct (ite (= c c) a b) a))(check-sat)"],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn reintroduced_boolean_argument_decides_unsat_through_its_link() {
    let declarations = concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-fun TRUE () U)(declare-fun FALSE () U)(declare-fun bool (Bool) U)",
        "(declare-fun mem (U U) Bool)(declare-fun apply (U U) U)(declare-fun dom (U) U)(declare-fun ran (U) U)",
        "(declare-fun g_s13_15 () U)(declare-fun g_s54_56 () U)(declare-fun g_s55$1_62 () U)",
        "(declare-fun g_s57$1_64 () U)(declare-fun g_s58$1_65 () U)(declare-fun g_s59$1_66 () U)",
        "(declare-fun g_s61_67 () U)(declare-fun g_s62_68 () U)(declare-fun g_s63_69 () U)",
    );
    let assertion = concat!(
        "(assert (= (bool (and (mem g_s61_67 (dom g_s54_56)) ",
        "(not (mem (apply g_s54_56 g_s61_67) (ran g_s55$1_62))) ",
        "(not (mem g_s61_67 g_s57$1_64))(not (mem g_s61_67 g_s58$1_65)) ",
        "(not (mem g_s61_67 g_s59$1_66))(= g_s63_69 FALSE)(= g_s62_68 g_s13_15))) TRUE))",
    );
    let (result, renewed) = session(
        &format!("{declarations}(assert (not (= TRUE FALSE)))(check-sat)"),
        &[
            &format!("(push 1){assertion}(check-sat)"),
            "(pop 1)(check-sat)",
            &format!(
                "{assertion}(assert (= (bool false) FALSE))\
                 (assert (mem g_s61_67 g_s57$1_64))(check-sat)"
            ),
        ],
        None,
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, [(0, 0)]);
}

#[test]
fn link_renewed_with_its_steps_supports_the_next_check() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (f (not (= a b))) x))(check-sat)",
        &[
            GAP,
            "(pop 1)(push 1)(assert (= a b))(assert (= (f (not (= a b))) x))\
             (assert (= (f false) y))(check-sat)",
            "(assert (distinct x y))(check-sat)",
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn link_renewed_without_a_step_supports_the_next_check() {
    let (result, renewed) = last_check(
        "(push 1)(assert (= (f p) x))(check-sat)",
        &[
            GAP,
            "(pop 1)(push 1)(assert (not p))(assert (= (f p) x))\
             (assert (= (f false) y))(check-sat)",
            "(assert (distinct x y))(check-sat)",
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn held_boolean_application_without_a_literal_is_encoded_again_with_its_argument() {
    let (result, renewed) = last_check(
        "(assert p)(check-sat)",
        &[
            "(push 1)(assert (r (or p q)))(check-sat)",
            "(pop 1)(check-sat)",
            "(push 1)(assert (r (or p q)))(assert (not (r true)))(check-sat)",
        ],
    );
    assert!(matches!(result, Ok(true)), "{result:?}");
    assert_eq!(renewed, []);
}

const NORMALIZED: &str = "(set-logic QF_UF)(declare-fun im.p1_ctl_2 () Bool)\
     (declare-fun im.reset () Bool)(declare-fun z$78 () Bool)(declare-fun p$2 () Bool)\
     (assert (= z$78 (ite im.reset false im.p1_ctl_2)))(check-sat)";

#[test]
fn definition_supported_by_a_revalidated_normalization_is_retained_on_append() {
    let (result, renewed) = session(NORMALIZED, &["(assert p$2)(check-sat)"], None);
    assert!(matches!(result, Ok(false)), "{result:?}");
    assert_eq!(renewed, []);
}

#[test]
fn definition_supported_by_a_revalidated_normalization_is_retained_on_repeat() {
    let (result, renewed) = session(NORMALIZED, &["(check-sat)"], None);
    assert!(matches!(result, Ok(false)), "{result:?}");
    assert_eq!(renewed, []);
}
