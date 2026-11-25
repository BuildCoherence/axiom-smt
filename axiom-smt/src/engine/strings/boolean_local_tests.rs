use super::*;
use crate::engine::strings::boolean::extended_skeleton;
use crate::engine::strings::driver::{decide_script, ScriptAnswer};
use crate::engine::strings::script::lower_script;
use crate::query::{CancellationToken, CheckLimits};
use std::time::Duration;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn proposal(text: &str, control: Rc<CheckControl>) -> Option<LocalConflict> {
    let source = lower_script(text, &live()).unwrap();
    let skeleton = extended_skeleton(&source).unwrap();
    let strings: Vec<_> = source
        .declarations
        .iter()
        .filter(|d| d.sort.sym_text() == Some("String"))
        .cloned()
        .collect();
    let items: Vec<_> = skeleton
        .atoms
        .iter()
        .map(|a| Queried {
            literals: vec![a.var.pos()],
            form: a.positive.clone(),
            integer: a.integer,
        })
        .collect();
    local_conflict(
        &source,
        &skeleton,
        &strings,
        &items,
        IntegerPolicy::LeastFill,
        &Rc::new(()),
        &control,
    )
}

#[test]
fn singleton_membership_and_nonempty_length_have_a_two_literal_core() {
    let text = "(declare-const x String)(assert (str.in_re x (str.to_re \"\")))(assert (>= (str.len x) 1))";
    let Some(LocalConflict::Integer(cores)) = proposal(text, live()) else {
        panic!("expected an integer core");
    };
    assert_eq!(cores.len(), 1);
    assert_eq!(cores[0].len(), 2);
}

#[test]
fn an_empty_membership_uses_a_checked_closure_without_a_length_premise() {
    assert!(matches!(
        proposal(
            "(declare-const x String)(assert (str.in_re x re.none))",
            live()
        ),
        Some(LocalConflict::Membership(_))
    ));
}

#[test]
fn component_cores_are_independent_of_assertion_order() {
    for body in [
        "(assert (str.in_re x (str.to_re \"\")))(assert (> (str.len x) 0))",
        "(assert (> (str.len x) 0))(assert (str.in_re x (str.to_re \"\")))",
    ] {
        assert!(matches!(
            proposal(&format!("(declare-const x String){body}"), live()),
            Some(LocalConflict::Integer(_))
        ));
    }
}

#[test]
fn a_stopped_or_spent_component_proposes_no_clause() {
    let text = "(declare-const x String)(assert (str.in_re x re.none))(assert (>= (str.len x) 1))";
    let token = CancellationToken::new();
    token.cancel();
    assert!(proposal(
        text,
        Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        }))
    )
    .is_none());
    for work in [0, 1] {
        assert!(proposal(text, Rc::new(live().within_work(work))).is_none());
    }
}

#[test]
fn a_stop_in_membership_search_is_not_an_empty_language() {
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::ZERO),
            ..CheckLimits::default()
        },
        || Duration::from_secs(1),
    ));
    let source = lower_script(
        "(declare-const x String)(assert (str.in_re x re.none))",
        &live(),
    )
    .unwrap();
    let skeleton = extended_skeleton(&source).unwrap();
    let strings = source.declarations.clone();
    let atom = &skeleton.atoms[0];
    let items = vec![Queried {
        literals: vec![atom.var.pos()],
        form: atom.positive.clone(),
        integer: false,
    }];
    let components = Components {
        source: &source,
        skeleton: &skeleton,
        strings: &strings,
        queried: &items,
        policy: IntegerPolicy::LeastFill,
        issuer: &Rc::new(()),
    };
    let group = Group {
        memberships: vec![0],
        ..Group::default()
    };
    assert!(components.component(0, &group, &control).is_none());
    assert!(control.poll().is_err());
}

#[test]
fn large_unrelated_memberships_do_not_hide_small_component_conflicts() {
    for membership in [
        "(str.to_re \"\")",
        "(re.inter (str.to_re \"a\") (str.to_re \"b\"))",
    ] {
        let text = format!("(declare-const attack String)(declare-const x String)(declare-const result String)(declare-const R RegLan)(assert (= R {membership}))(assert (str.in_re attack ((_ re.loop 5000 5000) (str.to_re \"a\"))))(assert (str.in_re x R))(assert (>= (str.len x) 1))(assert (= result (str.++ attack x)))(check-sat)");
        let control = Rc::new(CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(2)),
            ..CheckLimits::default()
        }));
        assert_eq!(decide_script(&text, &control).unwrap(), ScriptAnswer::Unsat);
    }
}

fn no_unsat(assertions: &str) {
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(2)),
        ..CheckLimits::default()
    }));
    let text = format!("(declare-const x String)(declare-const y String)(declare-const z String){assertions}(check-sat)");
    assert_ne!(
        decide_script(&text, &control).unwrap(),
        ScriptAnswer::Unsat,
        "{assertions}"
    );
}

#[test]
fn reversed_length_bounds_do_not_refute_epsilon_membership() {
    no_unsat("(assert (str.in_re x (str.to_re \"\")))(assert (>= 1 (str.len x)))");
}

#[test]
fn a_different_length_term_is_not_a_bound_on_the_member() {
    no_unsat("(assert (str.in_re x (str.to_re \"\")))(assert (>= (str.len (str.++ x z)) 1))");
}

#[test]
fn a_shadowed_variable_keeps_its_own_length_bound() {
    no_unsat("(assert (str.in_re x (str.to_re \"\")))(assert (let ((x y)) (>= (str.len x) 1)))");
}

#[test]
fn macro_parameters_keep_the_callers_variable() {
    no_unsat("(define-fun p ((x String)) Bool (>= (str.len x) 1))(assert (str.in_re x (str.to_re \"\")))(assert (p y))");
}

#[test]
fn nonnegative_length_bounds_allow_epsilon() {
    for bound in ["(> (str.len x) (- 1))", "(>= (str.len x) 0)"] {
        no_unsat(&format!(
            "(assert (str.in_re x (str.to_re \"\")))(assert {bound})"
        ));
    }
}

#[test]
fn conditional_memberships_are_not_mandatory() {
    no_unsat("(declare-const b Bool)(assert (ite b (str.in_re x (str.to_re \"\")) true))(assert (>= (str.len x) 1))");
}

#[test]
fn a_disjunctive_membership_does_not_refute_the_other_branch() {
    no_unsat("(assert (or (str.in_re x (str.to_re \"\")) (= y \"b\")))(assert (>= (str.len x) 1))");
}

#[test]
fn a_popped_length_bound_is_not_a_current_premise() {
    no_unsat("(assert (str.in_re x (str.to_re \"\")))(push 1)(assert (>= (str.len x) 1))(pop 1)");
}

#[test]
fn negated_nonempty_bounds_allow_epsilon() {
    no_unsat("(assert (str.in_re x (str.to_re \"\")))(assert (not (>= (str.len x) 1)))");
}

#[test]
fn disjunctive_aliases_do_not_transfer_length_bounds() {
    no_unsat("(declare-const b Bool)(assert (str.in_re x (str.to_re \"\")))(assert (or (= x y) b))(assert (>= (str.len y) 1))");
}

#[test]
fn disjunctive_regex_definitions_are_not_global_equalities() {
    no_unsat("(declare-const R RegLan)(assert (or (= R (str.to_re \"\")) (= R re.allchar)))(assert (str.in_re x R))(assert (>= (str.len x) 1))");
}

#[test]
fn undefined_or_cyclic_regex_constants_are_not_empty_languages() {
    no_unsat("(declare-const R RegLan)(assert (str.in_re x R))(assert (>= (str.len x) 1))");
    no_unsat("(declare-const R RegLan)(assert (= R (re.union R (str.to_re \"\"))))(assert (str.in_re x R))(assert (>= (str.len x) 1))");
}

#[test]
fn integer_bounds_remain_available_to_the_whole_query() {
    assert_eq!(decide_script("(declare-const x String)(declare-const i Int)(assert (= i 1))(assert (str.in_re x (str.to_re \"\")))(assert (>= (str.len x) i))(check-sat)", &live()).unwrap(), ScriptAnswer::Unsat);
}

#[test]
fn large_components_decline_within_their_structural_limits() {
    use crate::engine::strings::form::Form;
    assert_eq!(size(&Form::Num("1".repeat(64)), &live()), Some(1));
    assert_eq!(size(&Form::Num("1".repeat(65)), &live()), None);
    assert_eq!(
        size(&Form::List(vec![Form::Num("0".into()); NODES]), &live()),
        None
    );
    let mut nested = Form::Num("0".into());
    for _ in 0..=DEPTH {
        nested = Form::List(vec![nested]);
    }
    assert_eq!(size(&nested, &live()), None);
    assert!(proposal(
        "(declare-const x String)(assert (str.in_re x ((_ re.^ 2000) (str.to_re \"a\"))))",
        live()
    )
    .is_none());
}

#[test]
fn mixed_length_variables_and_folded_items_are_not_local_premises() {
    assert!(proposal("(declare-const x String)(declare-const y String)(assert (str.in_re x (str.to_re \"\")))(assert (>= (+ (str.len x) (str.len y)) 1))", live()).is_none());
    let source = lower_script(
        "(declare-const x String)(assert (str.in_re x re.none))",
        &live(),
    )
    .unwrap();
    let skeleton = extended_skeleton(&source).unwrap();
    let atom = &skeleton.atoms[0];
    let item = || Queried {
        literals: vec![atom.var.pos(), atom.var.pos()],
        form: atom.positive.clone(),
        integer: false,
    };
    for items in [vec![item()], (0..=ITEMS).map(|_| item()).collect()] {
        assert!(local_conflict(
            &source,
            &skeleton,
            &source.declarations,
            &items,
            IntegerPolicy::LeastFill,
            &Rc::new(()),
            &live()
        )
        .is_none());
    }
}
