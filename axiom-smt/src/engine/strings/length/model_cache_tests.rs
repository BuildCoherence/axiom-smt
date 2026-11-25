use super::super::formula::LinearAtom;
use super::super::tests::{budgets, live};
use super::super::{length_model, LengthCache};
use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn lower_bound() -> LengthFormula {
    LengthFormula {
        variables: 1,
        atoms: vec![LinearAtom {
            terms: vec![(0, 1.into())],
            relation: IntRelation::Ge,
            constant: 0.into(),
        }],
        nodes: vec![BoolNode::Atom(0)],
        assertions: vec![0],
    }
}

#[test]
fn cached_models_are_rechecked_and_separated_by_policy() {
    let mut cache = ModelCache::default();
    *cache.slot(IntegerPolicy::LeastFill) = Some(vec![11.into()]);
    *cache.slot(IntegerPolicy::FirstEligible) = Some(vec![13.into()]);
    for (policy, value) in [
        (IntegerPolicy::LeastFill, 11),
        (IntegerPolicy::FirstEligible, 13),
    ] {
        assert_eq!(
            solve_length_formula_cached(&lower_bound(), 1000, policy, live(), &mut cache),
            IntegerAnswer::Model(vec![value.into()])
        );
    }
    let mut equal = lower_bound();
    equal.atoms[0].relation = IntRelation::Eq;
    equal.atoms[0].constant = 3.into();
    assert_eq!(
        solve_length_formula_cached(&equal, 1000, IntegerPolicy::LeastFill, live(), &mut cache),
        IntegerAnswer::Model(vec![3.into()])
    );
    assert_eq!(
        solve_length_formula_cached(
            &lower_bound(),
            1000,
            IntegerPolicy::FirstEligible,
            live(),
            &mut cache
        ),
        IntegerAnswer::Model(vec![13.into()])
    );
    *cache.slot(IntegerPolicy::LeastFill) = Some(vec![]);
    assert_eq!(
        solve_length_formula_cached(&equal, 1000, IntegerPolicy::LeastFill, live(), &mut cache),
        IntegerAnswer::Model(vec![3.into()])
    );
}

#[test]
fn unsat_and_stopped_queries_do_not_replace_a_saved_model() {
    let mut cache = ModelCache::default();
    *cache.slot(IntegerPolicy::LeastFill) = Some(vec![11.into()]);
    let mut impossible = lower_bound();
    impossible.atoms.push(LinearAtom {
        terms: vec![(0, 1.into())],
        relation: IntRelation::Lt,
        constant: 0.into(),
    });
    impossible.nodes.push(BoolNode::Atom(1));
    impossible.assertions.push(1);
    assert_eq!(
        solve_length_formula_cached(
            &impossible,
            1000,
            IntegerPolicy::LeastFill,
            live(),
            &mut cache
        ),
        IntegerAnswer::Unsat
    );
    assert_eq!(
        solve_length_formula_cached(
            &lower_bound(),
            1000,
            IntegerPolicy::LeastFill,
            live(),
            &mut cache
        ),
        IntegerAnswer::Model(vec![11.into()])
    );
    let token = CancellationToken::new();
    token.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    }));
    assert_eq!(
        solve_length_formula_cached(
            &lower_bound(),
            1000,
            IntegerPolicy::LeastFill,
            control,
            &mut cache
        ),
        IntegerAnswer::Incomplete(IntegerIncomplete::Stopped)
    );
    assert_eq!(
        solve_length_formula_cached(
            &lower_bound(),
            1000,
            IntegerPolicy::LeastFill,
            live(),
            &mut cache
        ),
        IntegerAnswer::Model(vec![11.into()])
    );
}

#[test]
fn length_model_reuse_keeps_current_automata_and_variable_meanings() {
    let mut cache = LengthCache::default();
    for (name, letter, length) in [("x", "a", 2), ("y", "b", 2), ("z", "c", 3)] {
        let text=format!("(declare-const {name} String)(assert (str.in_re {name} (re.* (str.to_re \"{letter}\"))))(assert (= (str.len {name}) {length}))");
        let read = super::super::reader::read_script(&text).unwrap();
        let model = length_model(
            &read.script,
            &budgets(),
            &live(),
            &mut cache,
            IntegerPolicy::LeastFill,
        )
        .unwrap();
        assert_eq!(model.values[0], ExactInteger::from(length));
        let word = super::super::witness::word_of_length(
            &model.automata[0],
            &model.values[0],
            &budgets(),
            &live(),
        )
        .unwrap()
        .unwrap();
        assert!(word
            .iter()
            .all(|point| point.as_u32() == letter.chars().next().unwrap() as u32));
        assert_eq!(
            super::super::recheck::recheck(&read.script, &[word], &[], budgets().recheck, &live()),
            crate::certify::string_eval::StrEvalResult::Valid
        );
    }
}
