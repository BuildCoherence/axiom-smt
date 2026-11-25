use super::*;
use crate::certify::real_arithmetic::RealArithmeticEvidence;
use crate::certify::{AtomRef, Literal};
use crate::engine::theory::plugin::ExplanationKey;
use crate::engine::theory::{TheoryWitnessEvidence, TheoryWitnessRecord};

#[test]
fn consumption_witness_key_must_match_emitted_conflict() {
    let owner = PluginId::new(1);
    let key = ExplanationKey(3);
    let clause = vec![Var(1).neg(), Var(2).pos()];
    let mut hub = TheoryHub::<Combined>::new_combined(Vec::new()).unwrap();
    hub.mode
        .explanations
        .conflicts
        .push((owner, key, clause.clone()));
    let record = TheoryWitnessRecord {
        owner,
        explanation: Some(key),
        emitted_clause: clause.clone(),
        clause: clause.clone(),
        permutation: vec![0, 1],
        evidence: TheoryWitnessEvidence::Arithmetic(Box::new(RealArithmeticEvidence::Conflict {
            clause: vec![
                Literal::negative(AtomRef::SatVariable(1)),
                Literal::positive(AtomRef::SatVariable(2)),
            ]
            .into_boxed_slice(),
            rows: Box::new([]),
            bounds: Box::new([]),
            premises: Box::new([]),
        })),
    };
    let mut changed = record.clone();
    changed.explanation = Some(ExplanationKey(4));
    assert!(hub
        .bind_consumption_witness(owner, changed, &clause)
        .is_none());
    assert!(hub.consumption_witness_records().is_empty());
    assert!(hub
        .bind_consumption_witness(owner, record, &clause)
        .is_some());
    assert_eq!(hub.consumption_witness_records().len(), 1);
}

/// A consumed clause that repeats one literal of the emitted clause in place
/// of another claims that other position's literal for a second occurrence.
/// The binding check's used-or-different-literal test must reject it through
/// the different-literal half (the repeated literal's own position is only
/// claimed once), and the consumption lookup's occurrence index must reject
/// it because the repeated literal has only one emitted occurrence.
#[test]
fn consumption_rejects_repeated_emitted_literal() {
    let owner = PluginId::new(1);
    let key = ExplanationKey(3);
    let emitted = vec![Var(1).neg(), Var(2).pos()];
    let record = TheoryWitnessRecord {
        owner,
        explanation: Some(key),
        emitted_clause: emitted.clone(),
        clause: vec![Var(1).neg(), Var(1).neg()],
        permutation: vec![0, 1],
        evidence: TheoryWitnessEvidence::Arithmetic(Box::new(RealArithmeticEvidence::Conflict {
            clause: vec![
                Literal::negative(AtomRef::SatVariable(1)),
                Literal::negative(AtomRef::SatVariable(1)),
            ]
            .into_boxed_slice(),
            rows: Box::new([]),
            bounds: Box::new([]),
            premises: Box::new([]),
        })),
    };
    assert!(!record.is_bound_to(owner, &record.clause));

    let bound = TheoryWitnessRecord {
        clause: emitted.clone(),
        permutation: vec![0, 1],
        ..record
    };
    assert!(bound
        .for_consumption(&[Var(1).neg(), Var(1).neg()])
        .is_none());
}

#[test]
fn propagation_authentication_requires_the_captured_explanation_binding() {
    let owner = PluginId::new(1);
    let key = ExplanationKey(1 << 30);
    let target = Var(1).pos();
    let clause = vec![target, Var(0).neg()];
    let hub = TheoryHub::<Combined>::new_combined(Vec::new()).unwrap();
    hub.mode
        .explanations
        .causal
        .capture(owner, key, clause.clone());
    let binding = hub.mode.explanations.causal.resolve(&clause).unwrap();
    let record = TheoryWitnessRecord {
        owner,
        explanation: Some(key),
        emitted_clause: clause.clone(),
        clause: clause.clone(),
        permutation: vec![0, 1],
        evidence: TheoryWitnessEvidence::ArithmeticPropagation {
            evidence: Box::new(RealArithmeticEvidence::Conflict {
                clause: clause
                    .iter()
                    .map(|lit| Literal {
                        atom: AtomRef::SatVariable(lit.var().0),
                        positive: !lit.is_negated(),
                    })
                    .collect(),
                rows: Box::new([]),
                bounds: Box::new([]),
                premises: Box::new([]),
            }),
            binding,
            target,
        },
    };
    let mut forged = record.clone();
    let TheoryWitnessEvidence::ArithmeticPropagation { binding, .. } = &mut forged.evidence else {
        unreachable!()
    };
    *binding = super::super::causal::Binding::new(owner, key, clause.clone());
    assert!(hub
        .bind_consumption_witness(owner, forged, &clause)
        .is_none());
    assert!(hub.mode.explanations.conflicts.is_empty());
    assert!(hub
        .bind_consumption_witness(owner, record.clone(), &clause)
        .is_some());
    hub.mode.explanations.causal.clear_active();
    assert!(hub
        .bind_consumption_witness(owner, record, &clause)
        .is_none());
    assert_eq!(hub.consumption_witness_records().len(), 1);
}
