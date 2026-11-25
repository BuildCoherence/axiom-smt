use super::*;

#[test]
fn reason_lookup_keeps_the_consumed_key_when_a_later_key_has_the_same_clause() {
    let (input, _) = super::super::encode::input_for_test(
        "(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x x))",
    )
    .unwrap();
    let mut plugin = DatatypePlugin::new(PluginId::new(2), input.clone());
    let base = &input.bases[0];
    let clause: Vec<_> = base
        .choices
        .iter()
        .map(|choice| input.atom(choice.tester).lit)
        .collect();
    let witness = Witness {
        schema: Schema::Cases { base: 0 },
        clause: clause.clone(),
        equalities: Vec::new(),
    };
    let consumed = plugin.remember(witness.clone(), Vec::new());
    let reconstructed = plugin.remember(witness, Vec::new());
    assert_ne!(consumed, reconstructed);
    let actual = plugin.witness_record(consumed, &clause).unwrap();
    let later = plugin.witness_record(reconstructed, &clause).unwrap();
    assert!(std::ptr::eq(actual, &plugin.reasons[0].witness));
    assert!(!std::ptr::eq(actual, later));
    assert!(plugin
        .witness_record(ExplanationKey(u32::MAX), &clause)
        .is_none());
}
