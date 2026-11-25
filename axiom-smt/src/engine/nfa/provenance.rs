//! Where a frozen automaton came from: a leaf built from a term, or the
//! result of one operation on its operands. The provenance is fixed when the
//! automaton is frozen, rides on every copy, and binds a step to the
//! presented operands by content identity before anything trusts the result.

use crate::regular_language::{Nfa, NfaSource, StructuralIdentity};

use super::{NfaBuilder, NfaError, NfaOperation};

/// The counts an operation records with its operands: none, or the power
/// copy count, or the loop bounds.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum OperationCounts {
    /// The operation takes no counts: every operation but power and loop.
    Plain,
    /// Power's exact copy count.
    Power(u32),
    /// Loop's copy bounds.
    Loop { lo: u32, hi: u32 },
}

/// Where one frozen automaton came from: a leaf built from a term by a
/// source constructor, or the result of one operation.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NfaProvenance {
    /// A leaf built from a term: the source facet of the spelling.
    Leaf(NfaSource),
    /// The result of one operation on its recorded operands.
    Operation {
        operation: NfaOperation,
        /// The content identities of the operands, in the operation's
        /// order: equal for equal frozen contents, different otherwise.
        operands: Vec<StructuralIdentity>,
        counts: OperationCounts,
    },
}

impl NfaProvenance {
    /// One operation's record: the operation, the operand content
    /// identities in order, and the counts.
    pub(crate) fn operation(
        operation: NfaOperation,
        operands: Vec<StructuralIdentity>,
        counts: OperationCounts,
    ) -> Self {
        NfaProvenance::Operation {
            operation,
            operands,
            counts,
        }
    }
}

/// A frozen automaton with the provenance fixed at its freeze. Copying the
/// automaton copies the provenance with it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Provenanced {
    nfa: Nfa,
    provenance: NfaProvenance,
}

impl Provenanced {
    /// Fixes the provenance on one frozen automaton.
    pub(crate) fn new(nfa: Nfa, provenance: NfaProvenance) -> Self {
        Self { nfa, provenance }
    }

    pub(crate) fn nfa(&self) -> &Nfa {
        &self.nfa
    }

    pub(crate) fn into_nfa(self) -> Nfa {
        self.nfa
    }

    pub(crate) fn provenance(&self) -> &NfaProvenance {
        &self.provenance
    }
}

impl std::ops::Deref for Provenanced {
    type Target = Nfa;

    fn deref(&self) -> &Nfa {
        &self.nfa
    }
}

/// The one reason a presented step fails the re-check against the
/// recorded provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ProvenanceRefusal {
    /// The result is a leaf: it records no operation to re-check.
    LeafNotOperation,
    /// The presented operation is not the recorded one.
    OperationMismatch {
        recorded: NfaOperation,
        presented: NfaOperation,
    },
    /// The presented operand count is not the recorded count: an operand
    /// is missing, or one is presented that was never recorded.
    OperandCount { recorded: usize, presented: usize },
    /// One presented operand's content identity is not the recorded one:
    /// a wrong operand, or a swapped pair.
    OperandIdentity {
        position: usize,
        recorded: StructuralIdentity,
        presented: StructuralIdentity,
    },
    /// The presented counts are not the recorded counts: power's copy
    /// count or loop's bounds.
    CountMismatch {
        recorded: OperationCounts,
        presented: OperationCounts,
    },
}

/// Re-checks one step from its provenance before anything trusts the
/// result: the presented operation, the operands (identity for identity,
/// order for order) and the counts must be exactly the recorded ones. The
/// check reads only the provenance and the operands' content identities;
/// it does no language reasoning, so the content is decided by the oracle,
/// not by this binding.
pub(crate) fn recheck_step(
    result: &Provenanced,
    operation: NfaOperation,
    operands: &[&Nfa],
    counts: OperationCounts,
) -> Result<(), ProvenanceRefusal> {
    let (rec_op, rec_operands, rec_counts) = match result.provenance() {
        NfaProvenance::Leaf(_) => return Err(ProvenanceRefusal::LeafNotOperation),
        NfaProvenance::Operation {
            operation: op,
            operands: rec,
            counts: rec_counts,
        } => (*op, rec, *rec_counts),
    };
    if rec_op != operation {
        return Err(ProvenanceRefusal::OperationMismatch {
            recorded: rec_op,
            presented: operation,
        });
    }
    if rec_operands.len() != operands.len() {
        return Err(ProvenanceRefusal::OperandCount {
            recorded: rec_operands.len(),
            presented: operands.len(),
        });
    }
    for (position, (recorded, presented)) in rec_operands.iter().zip(operands).enumerate() {
        let presented_identity = presented.structural().clone();
        if recorded != &presented_identity {
            return Err(ProvenanceRefusal::OperandIdentity {
                position,
                recorded: recorded.clone(),
                presented: presented_identity,
            });
        }
    }
    if rec_counts != counts {
        return Err(ProvenanceRefusal::CountMismatch {
            recorded: rec_counts,
            presented: counts,
        });
    }
    Ok(())
}

/// Freezes one builder under the provenance fixed at the freeze.
pub(crate) fn freeze_provenanced(
    mut builder: NfaBuilder,
    provenance: NfaProvenance,
) -> Result<Provenanced, NfaError> {
    Ok(Provenanced::new(builder.freeze()?, provenance))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A two-state leaf with a labelled edge, frozen straight from the
    /// builder: the test-only route that bypasses the library's
    /// constructors.
    fn raw_nfa() -> Nfa {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let s0 = builder.add_state().expect("state fits");
        let s1 = builder.add_state().expect("state fits");
        builder.set_start(s0).expect("start fits");
        builder.set_accepting(s1).expect("flag fits");
        builder.add_labelled(s0, 0x61, 0x62, s1).expect("edge fits");
        builder.freeze().expect("build fits")
    }

    #[test]
    fn consuming_provenanced_automaton_preserves_owned_storage_and_identity() {
        let word = [crate::regular_language::CodePoint::new(0x61).unwrap()];
        let result = Nfa::literal_occurrence(&word, 17);
        let expected = result.nfa().clone();
        let start = crate::regular_language::NfaStateId::from_index(0);
        let edges = result.contents().labelled(start).as_ptr();
        let moved = result.into_nfa();
        assert_eq!(moved.contents(), expected.contents());
        assert_eq!(moved.structural(), expected.structural());
        assert_eq!(moved.source(), expected.source());
        assert_eq!(moved.contents().labelled(start).as_ptr(), edges);
    }

    #[test]
    fn recheck_refuses_an_operation_presented_to_a_leaf() {
        let leaf = Provenanced::new(raw_nfa(), NfaProvenance::Leaf(NfaSource::Mathematical));
        assert_eq!(
            recheck_step(&leaf, NfaOperation::Star, &[], OperationCounts::Plain,),
            Err(ProvenanceRefusal::LeafNotOperation),
            "a leaf records no operation"
        );
    }

    #[test]
    fn recheck_refuses_another_operation() {
        let a = raw_nfa();
        let b = raw_nfa();
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Union,
                vec![a.structural().clone(), b.structural().clone()],
                OperationCounts::Plain,
            ),
        );
        assert_eq!(
            recheck_step(
                &result,
                NfaOperation::Concat,
                &[&a, &b],
                OperationCounts::Plain
            ),
            Err(ProvenanceRefusal::OperationMismatch {
                recorded: NfaOperation::Union,
                presented: NfaOperation::Concat,
            }),
            "the presented operation is not the recorded one"
        );
    }

    #[test]
    fn recheck_refuses_a_missing_operand() {
        let a = raw_nfa();
        let b = raw_nfa();
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Concat,
                vec![a.structural().clone(), b.structural().clone()],
                OperationCounts::Plain,
            ),
        );
        assert_eq!(
            recheck_step(&result, NfaOperation::Concat, &[&a], OperationCounts::Plain),
            Err(ProvenanceRefusal::OperandCount {
                recorded: 2,
                presented: 1,
            }),
            "one recorded operand is missing from the presentation"
        );
    }

    #[test]
    fn recheck_refuses_a_wrong_operand_identity() {
        let a = raw_nfa();
        let b = raw_nfa();
        // Change the second state's label so `other`'s content identity
        // differs from `b`'s.
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let s0 = builder.add_state().expect("state fits");
        let s1 = builder.add_state().expect("state fits");
        builder.set_start(s0).expect("start fits");
        builder.set_accepting(s1).expect("flag fits");
        builder.add_labelled(s0, 0x62, 0x63, s1).expect("edge fits");
        let other = builder.freeze().expect("build fits");
        assert_ne!(b.structural(), other.structural());
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Concat,
                vec![a.structural().clone(), b.structural().clone()],
                OperationCounts::Plain,
            ),
        );
        assert_eq!(
            recheck_step(
                &result,
                NfaOperation::Concat,
                &[&a, &other],
                OperationCounts::Plain
            ),
            Err(ProvenanceRefusal::OperandIdentity {
                position: 1,
                recorded: b.structural().clone(),
                presented: other.structural().clone(),
            }),
            "the presented operand is not the recorded one"
        );
    }

    #[test]
    fn recheck_refuses_a_swapped_pair() {
        let a = raw_nfa();
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let s0 = builder.add_state().expect("state fits");
        builder.set_start(s0).expect("start fits");
        builder.add_labelled(s0, 0x61, 0x61, s0).expect("edge fits");
        let b = builder.freeze().expect("build fits");
        assert_ne!(a.structural(), b.structural());
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Concat,
                vec![a.structural().clone(), b.structural().clone()],
                OperationCounts::Plain,
            ),
        );
        assert_eq!(
            recheck_step(
                &result,
                NfaOperation::Concat,
                &[&b, &a],
                OperationCounts::Plain
            ),
            Err(ProvenanceRefusal::OperandIdentity {
                position: 0,
                recorded: a.structural().clone(),
                presented: b.structural().clone(),
            }),
            "order is part of the record, even for a distinct pair"
        );
    }

    #[test]
    fn recheck_refuses_a_wrong_count() {
        let a = raw_nfa();
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Power,
                vec![a.structural().clone()],
                OperationCounts::Power(2),
            ),
        );
        assert_eq!(
            recheck_step(
                &result,
                NfaOperation::Power,
                &[&a],
                OperationCounts::Power(3)
            ),
            Err(ProvenanceRefusal::CountMismatch {
                recorded: OperationCounts::Power(2),
                presented: OperationCounts::Power(3),
            }),
            "the presented copy count is not the recorded one"
        );
        assert_eq!(
            recheck_step(&result, NfaOperation::Power, &[&a], OperationCounts::Plain),
            Err(ProvenanceRefusal::CountMismatch {
                recorded: OperationCounts::Power(2),
                presented: OperationCounts::Plain,
            }),
            "a missing count is not the recorded one"
        );
    }

    #[test]
    fn a_correct_presentation_rechecks_clean() {
        let a = raw_nfa();
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Power,
                vec![a.structural().clone()],
                OperationCounts::Power(2),
            ),
        );
        assert_eq!(
            recheck_step(
                &result,
                NfaOperation::Power,
                &[&a],
                OperationCounts::Power(2)
            ),
            Ok(())
        );
        let loop_result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Loop,
                vec![a.structural().clone()],
                OperationCounts::Loop { lo: 1, hi: 2 },
            ),
        );
        assert_eq!(
            recheck_step(
                &loop_result,
                NfaOperation::Loop,
                &[&a],
                OperationCounts::Loop { lo: 1, hi: 2 }
            ),
            Ok(())
        );
    }

    #[test]
    fn a_copy_keeps_its_provenance() {
        let result = Provenanced::new(
            raw_nfa(),
            NfaProvenance::operation(
                NfaOperation::Star,
                vec![raw_nfa().structural().clone()],
                OperationCounts::Plain,
            ),
        );
        let copy = result.clone();
        assert_eq!(result.provenance(), copy.provenance());
        assert_eq!(result.contents(), copy.contents());
    }
}
