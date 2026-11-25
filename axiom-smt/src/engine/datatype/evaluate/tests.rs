use std::rc::Rc;

use crate::engine::sat::SolveResult;
use crate::query::CheckLimits;

use super::*;

fn accepted(source: &str) -> (Rc<Input>, FlatModel) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared =
        super::super::encode::prepare_solver(source, control.clone(), usize::MAX).unwrap();
    assert_eq!(
        prepared.solver.solve(&[], &mut || control.poll().is_err()),
        SolveResult::Sat
    );
    let flat = super::super::model::build_with_control(
        &prepared.input,
        prepared
            .solver
            .theory()
            .datatype()
            .model_snapshot()
            .unwrap(),
        &control,
        usize::MAX,
    )
    .unwrap();
    (prepared.input, flat)
}

fn check(source: &str) {
    let (input, model) = accepted(source);
    let control = CheckControl::new(&CheckLimits::default());
    evaluate(&input, &model, &control, usize::MAX).unwrap();
}

#[test]
fn exported_function_rows_match_constructed_values() {
    check("(set-logic QF_UFDT)(declare-datatype D ((A)(B)))(declare-fun f (D) D)(assert (= (f A) B))(assert (= (f B) A))(check-sat)");
}

#[test]
fn exported_multiple_function_arguments_keep_order() {
    check("(set-logic QF_UFDT)(declare-datatype D ((A)(B)))(declare-fun f (D D) D)(assert (= (f A B) B))(assert (= (f B A) A))(check-sat)");
}

#[test]
fn exported_wrong_constructor_selector_uses_its_table() {
    check(
        "(set-logic QF_DT)(declare-datatype N ((z)(s (p N))))(assert (= (p z) (s z)))(check-sat)",
    );
}

#[test]
fn evaluator_recomputes_original_assertions_and_refuses_a_wrong_value() {
    let (input, mut model) = accepted("(set-logic QF_DT)(declare-datatype N ((z)(s (p N))))(declare-const x N)(assert (= x (s z)))(check-sat)");
    let zero = model
        .nodes
        .iter()
        .position(|node| matches!(node, ValueNode::Datatype { constructor: 0, .. }))
        .unwrap();
    assert_eq!(model.constants.len(), 1);
    model.constants[0].1 = zero;
    let control = CheckControl::new(&CheckLimits::default());
    assert!(evaluate(&input, &model, &control, usize::MAX)
        .unwrap_err()
        .contains("FalseAssertion(0)"));
}

#[test]
fn exporter_evaluates_and_drops_a_250000_deep_value_on_the_default_stack() {
    let (input, _) = accepted("(set-logic QF_DT)(declare-datatype N ((z)(s (p N))))(declare-const x N)(assert (= x x))(check-sat)");
    let constant = input
        .terms
        .iter()
        .find(|term| match term.operator {
            Operator::Apply(declaration) => {
                input.context.declaration(declaration).unwrap().name == "x"
            }
            _ => false,
        })
        .unwrap()
        .term;
    let mut nodes = Vec::with_capacity(250001);
    nodes.push(ValueNode::Datatype {
        instance: 0,
        constructor: 0,
        fields: Vec::new(),
    });
    for child in 0..250000 {
        nodes.push(ValueNode::Datatype {
            instance: 0,
            constructor: 1,
            fields: vec![child],
        });
    }
    let model = FlatModel {
        nodes,
        term_values: FxHashMap::default(),
        constants: vec![(constant, 250000)],
        functions: Vec::new(),
        selectors: Vec::new(),
        defaults: Vec::new(),
    };
    let control = CheckControl::new(&CheckLimits::default());
    evaluate(&input, &model, &control, usize::MAX).unwrap();
}

#[test]
fn exporter_keeps_cancellation_and_node_bounds() {
    let (input, model) = accepted("(set-logic QF_DT)(declare-datatype D ((A)(B)))(declare-const x D)(assert (= x A))(check-sat)");
    let control = CheckControl::new(&CheckLimits::default());
    assert!(evaluate(&input, &model, &control, 0)
        .unwrap_err()
        .contains("node bound"));
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(evaluate(&input, &model, &cancelled, usize::MAX)
        .unwrap_err()
        .contains("Cancelled"));
}

#[test]
fn exported_instances_match_expansion_and_ordinary_values_are_evaluated() {
    check("(set-logic QF_DT)(declare-sort U 0)(declare-datatypes ((L 1)) ((par (T) ((nil)(cons (head T)(tail (L T)))))))(declare-const a U)(declare-const b U)(declare-const x (L U))(assert (distinct a b))(assert (= x (cons a (as nil (L U)))))(assert (= (match x (((cons h t) h) ((nil) b))) a))(check-sat)");
}
