use super::*;
use crate::engine::datatype::check::{CheckedSink, Schema, Witness};
use crate::engine::sat::certificate::ProofPolicy;
use crate::engine::theory::TheoryWitnessEvidence;
use std::cell::RefCell;
use std::rc::Rc;

#[test]
fn native_hook_keeps_propagation_key_and_refuses_an_equivalent_later_key() {
    let (input, seeds) = crate::engine::datatype::input_for_test(
        "(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x x))",
    )
    .unwrap();
    let control = Rc::new(crate::check_control::CheckControl::new(
        &crate::query::CheckLimits::default(),
    ));
    let mut hub = TheoryHub::new_datatype(input.clone(), control).unwrap();
    let clause: Vec<_> = input.bases[0]
        .choices
        .iter()
        .map(|choice| input.atom(choice.tester).lit)
        .collect();
    assert_eq!(clause.len(), 2);
    let witness = Witness {
        schema: Schema::Cases { base: 0 },
        clause: clause.clone(),
        equalities: Vec::new(),
    };
    let plugin = match &mut hub.mode.plugins[0] {
        PluginSlot::Datatype(plugin) => plugin,
        _ => unreachable!(),
    };
    let consumed = plugin.remember(witness.clone(), vec![!clause[1]]);
    let variables = input
        .atoms
        .iter()
        .map(|atom| atom.lit.var().index())
        .max()
        .unwrap()
        + 1;
    let mut values = vec![crate::engine::lit::LBool::Undef; variables * 2];
    values[(!clause[1]).index()] = crate::engine::lit::LBool::True;
    values[clause[1].index()] = crate::engine::lit::LBool::False;
    let mut requests = super::super::TheoryRequests::default();
    {
        let mut theory = super::super::TheoryCtx::for_search(
            &values,
            0,
            &mut requests,
            &[],
            u32::try_from(variables).unwrap(),
        );
        let mut cx = super::super::plugin::PluginCtx::new(
            PluginId::new(2),
            &mut theory,
            &mut hub.mode.explanations,
        );
        cx.propagate(clause[0], consumed);
    }
    assert_eq!(requests.propagations, vec![clause[0]]);
    let plugin = match &mut hub.mode.plugins[0] {
        PluginSlot::Datatype(plugin) => plugin,
        _ => unreachable!(),
    };
    let reconstructed = plugin.remember(witness, vec![!clause[1]]);
    assert_ne!(consumed, reconstructed);
    let mut antecedents = Vec::new();
    hub.explain(requests.propagations[0], &mut antecedents);
    assert_eq!(antecedents, vec![!clause[1]]);
    assert!(hub.certificate_payload(&clause).is_none());
    let actual = hub.theory_witness_record(&clause).unwrap();
    assert_eq!(actual.explanation, Some(consumed));
    let TheoryWitnessEvidence::Datatype { binding, .. } = &actual.evidence else {
        unreachable!()
    };
    assert_eq!(binding.reason, consumed);
    let later = hub
        .datatype()
        .witness_record(reconstructed, &clause)
        .unwrap()
        .clone();
    let mut different = actual.clone();
    different.explanation = Some(reconstructed);
    different.evidence = TheoryWitnessEvidence::Datatype {
        witness: Box::new(later),
        binding: binding.clone(),
    };
    let mut good = CheckedSink::new(
        input.clone(),
        seeds.clone(),
        Rc::new(RefCell::new(vec![actual.clone()])),
    )
    .unwrap();
    good.check_theory_witness_record(&actual, &clause).unwrap();
    let mut bad =
        CheckedSink::new(input, seeds, Rc::new(RefCell::new(vec![different.clone()]))).unwrap();
    assert!(bad
        .check_theory_witness_record(&different, &clause)
        .is_err());
}
