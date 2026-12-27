//! Synthetic-payload tests for the gate-to-clause check; no engine type is
//! used, the payload is built by hand.

use crate::certify::SatLiteral;

use super::{
    check_bit_blast, AcceptedBitBlast, BitBlast, BitBlastError, BitRoot, BitWire, WireLit,
};

fn lit(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

fn pos(variable: u32) -> SatLiteral {
    lit(variable, true)
}

fn neg(variable: u32) -> SatLiteral {
    lit(variable, false)
}

fn wire_ref(wire: u32, negated: bool) -> WireLit {
    WireLit { wire, negated }
}

/// Two inputs, one gate, one positive root: the smallest honest payload.
fn small_honest() -> BitBlast<u32> {
    BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::And(wire_ref(0, false), wire_ref(1, false)),
        ],
        identities: vec![9, 8, 7],
        var_of: vec![0, 1, 2],
        roots: vec![BitRoot::Wire(wire_ref(2, false))],
        clauses: vec![
            vec![neg(2), pos(0)],
            vec![neg(2), pos(1)],
            vec![pos(2), neg(0), neg(1)],
            vec![pos(2)],
        ]
        .into(),
        num_vars: 3,
    }
}

/// The same shape with one negated fanin, whose definition differs in polarity.
fn negated_operand_honest() -> BitBlast<u32> {
    BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::And(wire_ref(0, true), wire_ref(1, false)),
        ],
        identities: vec![1, 2, 3],
        var_of: vec![0, 1, 2],
        roots: vec![BitRoot::Wire(wire_ref(2, true))],
        clauses: vec![
            vec![neg(2), neg(0)],
            vec![neg(2), pos(1)],
            vec![pos(2), pos(0), neg(1)],
            vec![neg(2)],
        ]
        .into(),
        num_vars: 3,
    }
}

#[test]
fn honest_payloads_are_accepted() {
    assert!(check_bit_blast(&small_honest()).is_ok());
    assert!(check_bit_blast(&negated_operand_honest()).is_ok());
}

/// The red target for a checker that stops requiring any one definition clause
/// shape: each of the three gate clauses, removed, must be rejected.
#[test]
fn definition_clause_deletion_is_rejected() {
    for drop in 0..3usize {
        let mut payload = small_honest();
        payload.clauses.remove(drop);
        assert!(
            matches!(
                check_bit_blast(&payload),
                Err(BitBlastError::MissingDefinition { wire: 2 })
            ),
            "dropping gate clause {drop} must be a missing-definition rejection"
        );
    }
}

/// The red target for a checker that tolerates duplicates.
#[test]
fn clause_doubling_is_rejected() {
    for clone in 0..4usize {
        let mut payload = small_honest();
        payload.clauses.push(payload.clauses[clone].to_vec());
        assert!(
            matches!(
                check_bit_blast(&payload),
                Err(BitBlastError::DuplicateClause { clause: 4 })
            ),
            "duplicating clause {clone} must be a duplicate rejection"
        );
    }
}

/// The red target for a checker that tolerates clauses outside the definition
/// and root roles.
#[test]
fn extra_unit_clause_is_rejected() {
    for variable in 0..3u32 {
        for polarity in [false, true] {
            let mut payload = small_honest();
            payload.clauses.push(vec![lit(variable, polarity)]);
            assert!(
                matches!(
                    check_bit_blast(&payload),
                    Err(BitBlastError::ExtraClause { clause: 4 })
                        | Err(BitBlastError::DuplicateClause { clause: 4 })
                ),
                "the extra unit over variable {variable} polarity {polarity} must be rejected"
            );
        }
    }
}

/// The red target for a checker that stops requiring the root units.
#[test]
fn root_unit_removal_is_rejected() {
    let mut payload = small_honest();
    payload.clauses.pop();
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::MissingRootUnit { root: 0 })
    ));
    let mut false_root = small_honest();
    false_root.roots.push(BitRoot::False);
    false_root.clauses.push(Vec::new());
    assert!(check_bit_blast(&false_root).is_ok());
    false_root.clauses.pop();
    assert!(
        matches!(
            check_bit_blast(&false_root),
            Err(BitBlastError::MissingRootUnit { root: 1 })
        ),
        "the constant-false root's empty clause must be required"
    );
}

/// The red target for a checker with the acyclicity pass off.
#[test]
fn cycle_is_rejected() {
    let two_gate_cycle = BitBlast::<u32> {
        wires: vec![
            BitWire::And(wire_ref(1, false), wire_ref(3, false)),
            BitWire::And(wire_ref(2, false), wire_ref(0, false)),
            BitWire::Input,
            BitWire::Input,
        ],
        identities: vec![0, 1, 2, 3],
        var_of: vec![0, 1, 2, 3],
        roots: vec![],
        clauses: vec![].into(),
        num_vars: 4,
    };
    assert!(matches!(
        check_bit_blast(&two_gate_cycle),
        Err(BitBlastError::Cycle { wire: 0 })
    ));
    let self_loop = BitBlast::<u32> {
        wires: vec![
            BitWire::And(wire_ref(0, false), wire_ref(1, false)),
            BitWire::Input,
        ],
        identities: vec![0, 1],
        var_of: vec![0, 1],
        roots: vec![],
        clauses: vec![].into(),
        num_vars: 2,
    };
    assert!(matches!(
        check_bit_blast(&self_loop),
        Err(BitBlastError::Cycle { wire: 0 })
    ));
}

/// The red target for a checker with the reference range check off.
#[test]
fn out_of_range_reference_is_rejected() {
    let mut payload = small_honest();
    payload.wires[2] = BitWire::And(wire_ref(0, false), wire_ref(3, false));
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::OperandOutOfWires {
            wire: 2,
            operand: super::Operand::Right,
            target: 3
        })
    ));
    let mut root_payload = small_honest();
    root_payload.roots[0] = BitRoot::Wire(wire_ref(5, true));
    assert!(matches!(
        check_bit_blast(&root_payload),
        Err(BitBlastError::RootOutOfWires { root: 0, target: 5 })
    ));
}

#[test]
fn identical_and_complementary_operands_are_rejected() {
    let mut payload = small_honest();
    payload.wires[2] = BitWire::And(wire_ref(0, false), wire_ref(0, false));
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::IdenticalOperands { wire: 2 })
    ));
    payload.wires[2] = BitWire::And(wire_ref(0, false), wire_ref(0, true));
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::ComplementaryOperands { wire: 2 })
    ));
}

/// The red target for a checker that tolerates two wires on one variable.
#[test]
fn shared_variable_is_rejected() {
    let mut payload = small_honest();
    payload.var_of[1] = 0;
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::SharedVariable { wire: 1, other: 0 })
    ));
}

/// The declared variable count equals the wire count; above and below it is a
/// typed refusal before any table is sized by it, and a stray per-wire
/// variable is still the out-of-range kind.
#[test]
fn variable_count_mismatch_is_rejected() {
    let mut raised = small_honest();
    raised.num_vars = 4;
    assert!(matches!(
        check_bit_blast(&raised),
        Err(BitBlastError::DeclaredVariableCountMismatch {
            wires: 3,
            declared: 4
        })
    ));
    let mut lowered = small_honest();
    lowered.num_vars = 2;
    assert!(matches!(
        check_bit_blast(&lowered),
        Err(BitBlastError::DeclaredVariableCountMismatch {
            wires: 3,
            declared: 2
        })
    ));
    let mut stray = small_honest();
    stray.var_of[0] = 9;
    assert!(matches!(
        check_bit_blast(&stray),
        Err(BitBlastError::VariableBeyondDeclared {
            wire: 0,
            variable: 9
        })
    ));
}

/// A declared variable count of u32::MAX is refused by the upfront count
/// check, not by a table sized by it: no allocation is made by the count.
#[test]
fn the_declared_variable_count_is_checked_before_allocation() {
    let mut bomb = small_honest();
    bomb.num_vars = u32::MAX;
    assert!(matches!(
        check_bit_blast(&bomb),
        Err(BitBlastError::DeclaredVariableCountMismatch {
            wires: 3,
            declared: u32::MAX
        })
    ));
}

/// The red target for a checker that ignores operand polarity: the negated
/// fanin's definition differs from the positive one in every clause.
#[test]
fn honest_negated_operand_circuits_are_accepted() {
    assert!(check_bit_blast(&negated_operand_honest()).is_ok());
}

#[test]
fn literal_flips_in_any_clause_are_rejected() {
    for clause in 0..4usize {
        for literal in 0..small_honest().clauses[clause].len() {
            let mut payload = small_honest();
            let lit = &mut payload.clauses[clause][literal];
            lit.positive = !lit.positive;
            assert!(
                check_bit_blast(&payload).is_err(),
                "flipping clause {clause} literal {literal} must be rejected"
            );
        }
    }
}

#[test]
fn table_length_mismatches_are_rejected() {
    let mut identity = small_honest();
    identity.identities.push(0);
    assert!(matches!(
        check_bit_blast(&identity),
        Err(BitBlastError::IdentityCountMismatch { .. })
    ));
    let mut variable = small_honest();
    variable.var_of.pop();
    assert!(matches!(
        check_bit_blast(&variable),
        Err(BitBlastError::WireVariableLengthMismatch { .. })
    ));
}

fn accept(payload: BitBlast<u32>) -> AcceptedBitBlast<u32> {
    check_bit_blast(&payload).expect("honest payload accepted")
}

/// The red target for a token that compares only sizes: every one of five
/// different changes after acceptance must make the token say no.
#[test]
fn token_recognises_the_accepted_payload_and_rejects_changes() {
    let payload = small_honest();
    let token = accept(payload.clone());
    assert!(token.matches(&payload));

    let mut flipped = payload.clone();
    flipped.clauses[0][0].positive = !flipped.clauses[0][0].positive;
    assert!(!token.matches(&flipped), "a flipped clause literal");

    let mut rooted = payload.clone();
    rooted.roots[0] = BitRoot::Wire(wire_ref(2, true));
    assert!(!token.matches(&rooted), "a flipped root polarity");

    let mut swapped = payload.clone();
    swapped.var_of[2] = 1;
    assert!(!token.matches(&swapped), "a changed wire variable");

    let mut widened = payload.clone();
    widened.num_vars = 4;
    assert!(!token.matches(&widened), "a changed variable count");

    let mut rewired = payload.clone();
    rewired.wires[2] = BitWire::And(wire_ref(0, false), wire_ref(1, true));
    assert!(!token.matches(&rewired), "a changed gate operand polarity");

    let mut reidentified = payload.clone();
    reidentified.identities[0] = 0;
    assert!(!token.matches(&reidentified), "a changed opaque identity");
}

/// A payload clause matches its expected clause as a set: positions may come in
/// any order and repeat, also beyond three positions.
#[test]
fn clauses_match_as_sets_of_at_most_three_members() {
    let mut payload = small_honest();
    payload.clauses = vec![
        vec![pos(0), neg(2), pos(0)],
        vec![pos(1), neg(2)],
        vec![neg(1), neg(0), pos(2), neg(1), neg(0)],
        vec![pos(2), pos(2), pos(2), pos(2)],
    ]
    .into();
    assert!(check_bit_blast(&payload).is_ok());
    for (clause, extra) in [
        (vec![pos(2), neg(0), neg(1), pos(0)], 2),
        (vec![neg(2), pos(0), pos(1), neg(1)], 0),
        (vec![neg(2), pos(0), neg(2), pos(1), neg(1)], 0),
    ] {
        let mut payload = small_honest();
        payload.clauses.replace(extra, clause);
        assert!(
            matches!(
                check_bit_blast(&payload),
                Err(BitBlastError::ExtraClause { clause }) if clause == extra as u32
            ),
            "four distinct members match no expected clause"
        );
    }
}

/// The clause list is a multiset whatever its order: a reversed honest list is accepted, and one
/// of equal length that repeats a clause in place of another is rejected.
#[test]
fn clause_order_does_not_change_the_multiset_match() {
    let mut reversed = small_honest();
    let mut clauses: Vec<Vec<SatLiteral>> = reversed.clauses.iter().map(<[_]>::to_vec).collect();
    clauses.reverse();
    reversed.clauses = clauses.into();
    assert!(check_bit_blast(&reversed).is_ok());
    for (slot, copied) in [(1, 0), (3, 2), (0, 3)] {
        let mut payload = small_honest();
        let clause = payload.clauses[copied].to_vec();
        payload.clauses.replace(slot, clause);
        assert!(
            matches!(
                check_bit_blast(&payload),
                Err(BitBlastError::DuplicateClause { .. } | BitBlastError::ExtraClause { .. })
            ),
            "clause {copied} in place of clause {slot}"
        );
    }
}

/// Equal expected clauses are each matched once, in any payload order.
#[test]
fn equal_root_units_are_each_matched_once() {
    let mut payload = small_honest();
    payload.roots = vec![BitRoot::Wire(wire_ref(2, false)); 3];
    payload.clauses.splice(0..0, [vec![pos(2)], vec![pos(2)]]);
    assert!(check_bit_blast(&payload).is_ok());
    let mut missing = payload.clone();
    missing.clauses.remove(0);
    assert!(matches!(
        check_bit_blast(&missing),
        Err(BitBlastError::MissingRootUnit { root: 2 })
    ));
    payload.clauses.push(vec![pos(2), pos(2)]);
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::DuplicateClause { clause: 6 })
    ));
}
#[test]
fn constant_and_repeated_roots_require_every_nontrivial_row() {
    let mut payload = small_honest();
    payload.roots.extend([
        BitRoot::True,
        BitRoot::False,
        BitRoot::Wire(wire_ref(2, false)),
        BitRoot::True,
    ]);
    payload.clauses.push(vec![]);
    payload.clauses.push(vec![pos(2)]);
    assert!(check_bit_blast(&payload).is_ok());
    let mut changed = payload.clone();
    changed.clauses.replace(4, vec![pos(2)]);
    assert!(matches!(
        check_bit_blast(&changed),
        Err(BitBlastError::DuplicateClause { .. })
    ));
    payload.clauses.remove(5);
    assert!(matches!(
        check_bit_blast(&payload),
        Err(BitBlastError::MissingRootUnit { root: 3 })
    ));
}

#[test]
fn allocation_checker_storage_returns_memory_stop() {
    use crate::check_control::{CheckControl, ProducerFailure, ResourceKind, StopReason};
    let payload = BitBlast {
        wires: vec![BitWire::Input; 4096],
        identities: (0..4096u32).collect(),
        var_of: (0..4096u32).collect(),
        roots: vec![],
        clauses: vec![].into(),
        num_vars: 4096,
    };
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let result = crate::check_control::test_allocations::refusing_allocations_from(4096, || {
        super::check_bit_blast_with(&payload, &control)
    });
    let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
    assert!(matches!(result, Err(ProducerFailure::Stopped(actual)) if actual == reason));
    assert_eq!(control.poll(), Err(reason));
    assert!(check_bit_blast(&payload).is_ok());
}

#[test]
fn allocation_accepted_content_returns_memory_stop() {
    use crate::check_control::{CheckControl, ResourceKind, StopReason};
    let payload = BitBlast {
        wires: vec![],
        identities: vec![0u32; 4096],
        var_of: vec![],
        roots: vec![],
        clauses: vec![vec![
            super::SatLiteral {
                variable: 0,
                positive: true
            };
            4096
        ]]
        .into(),
        num_vars: 0,
    };
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let result = crate::check_control::test_allocations::refusing_allocations_from(4096, || {
        payload.copy_with(&control)
    });
    let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
    assert!(matches!(result, Err(actual) if actual == reason));
    assert_eq!(control.poll(), Err(reason));
    assert!(
        payload
            .copy_with(&CheckControl::new(&crate::query::CheckLimits::default()))
            .unwrap()
            == payload
    );
}

#[test]
fn sharing_clause_literals_does_not_allocate_their_contents() {
    use crate::check_control::CheckControl;
    let payload = BitBlast {
        wires: vec![],
        identities: Vec::<u32>::new(),
        var_of: vec![],
        roots: vec![],
        clauses: vec![vec![
            super::SatLiteral {
                variable: 0,
                positive: true
            };
            4096
        ]]
        .into(),
        num_vars: 0,
    };
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let copied = crate::check_control::test_allocations::refusing_allocations_from(4096, || {
        payload.copy_with(&control)
    })
    .unwrap();
    assert!(copied == payload);
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn oversized_bitblast_storage_returns_memory_stop() {
    use crate::check_control::{CheckControl, ResourceKind, StopReason};
    for (wires, gates, roots) in [(0, usize::MAX, 0), (0, 0, usize::MAX), (usize::MAX, 0, 0)] {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
        assert_eq!(
            super::preflight_storage(wires, gates, roots, &control),
            Err(reason)
        );
        assert_eq!(control.poll(), Err(reason));
    }
}

#[test]
fn bitblast_storage_capacity_accepts_addressable_estimates() {
    for (wires, gates, roots) in [(0, 32_000_000, 0), (12_000_000, 12_000_000, 300_000)] {
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            super::preflight_storage(wires, gates, roots, &control),
            Ok(())
        );
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn bitblast_storage_preserves_small_work_and_cancellation() {
    use crate::check_control::{CheckControl, StopReason};
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    assert_eq!(super::preflight_storage(3, 1, 1, &control), Ok(()));
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&crate::query::CheckLimits {
        cancellation: Some(cancellation),
        ..Default::default()
    });
    assert_eq!(
        super::preflight_storage(usize::MAX, usize::MAX, usize::MAX, &control),
        Err(StopReason::Cancelled)
    );
}
