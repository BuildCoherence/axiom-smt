//! The independent second-layer check: a plain gate list, one SAT variable per
//! wire, requested roots, and a clause list are accepted only when the clauses
//! are exactly the complete translation of the gates and roots.

use std::collections::hash_map::Entry;
use std::sync::Arc;

use super::bitblast_work::{Work, WorkError};
use super::hash::IdentityHashMap;
use super::schema::SatLiteral;
use crate::check_control::{CheckControl, ProducerFailure, ResourceKind, StopReason};

#[path = "bitblast_clauses.rs"]
mod clauses;
pub(crate) use clauses::{ClauseView, Clauses};

#[cfg(test)]
#[path = "bitblast_stream_tests.rs"]
mod stream_tests;

/// One signed reference to a wire by index, earlier or later in the list.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WireLit {
    pub(crate) wire: u32,
    pub(crate) negated: bool,
}

/// One wire: an input, or an AND gate with two signed operand references.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BitWire {
    Input,
    And(WireLit, WireLit),
}

/// One requested root: a constant, or a signed wire reference.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BitRoot {
    True,
    False,
    Wire(WireLit),
}

/// The neutral payload of a lowered gate cone. `identities` carries one opaque
/// value per wire that this check does not interpret.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct BitBlast<I> {
    pub(crate) wires: Vec<BitWire>,
    pub(crate) identities: Vec<I>,
    pub(crate) var_of: Vec<u32>,
    pub(crate) roots: Vec<BitRoot>,
    pub(crate) clauses: Clauses<SatLiteral>,
    pub(crate) num_vars: u32,
}

impl<I: Clone> BitBlast<I> {
    pub(crate) fn copy_with(&self, control: &CheckControl) -> Result<Self, StopReason> {
        let mut work = Work::new(control, usize::MAX).map_err(|error| error.stop(control))?;
        let copied = (|| -> Result<Self, WorkError> {
            let clauses = self.clauses.clone();
            let result = Self {
                wires: work.copy(&self.wires)?,
                identities: work.copy(&self.identities)?,
                var_of: work.copy(&self.var_of)?,
                roots: work.copy(&self.roots)?,
                clauses,
                num_vars: self.num_vars,
            };
            work.poll()?;
            Ok(result)
        })();
        copied.map_err(|error| error.stop(control))
    }
}

/// One of a gate's two operand slots.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operand {
    Left,
    Right,
}

/// A typed rejection; the variant names the first defect and the wire, root,
/// or clause concerned.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BitBlastError {
    IdentityCountMismatch {
        wires: usize,
        identities: usize,
    },
    WireVariableLengthMismatch {
        wires: usize,
        variables: usize,
    },
    DeclaredVariableCountMismatch {
        wires: u32,
        declared: u32,
    },
    OperandOutOfWires {
        wire: u32,
        operand: Operand,
        target: u32,
    },
    RootOutOfWires {
        root: u32,
        target: u32,
    },
    Cycle {
        wire: u32,
    },
    IdenticalOperands {
        wire: u32,
    },
    ComplementaryOperands {
        wire: u32,
    },
    VariableBeyondDeclared {
        wire: u32,
        variable: u32,
    },
    SharedVariable {
        wire: u32,
        other: u32,
    },
    UnusedVariable {
        variable: u32,
    },
    ExtraClause {
        clause: u32,
    },
    DuplicateClause {
        clause: u32,
    },
    MissingDefinition {
        wire: u32,
    },
    MissingRootUnit {
        root: u32,
    },
}

/// The token of one accepted payload; only the check mints it.
pub(crate) struct AcceptedBitBlast<I>(Arc<BitBlast<I>>);

impl<I: Clone + Eq> AcceptedBitBlast<I> {
    fn accept(payload: &BitBlast<I>, control: &CheckControl) -> Result<Self, StopReason> {
        let payload = payload.copy_with(control)?;
        control.poll()?;
        Ok(Self(Arc::new(payload)))
    }

    /// The accepted payload the token was minted on.
    pub(crate) fn payload(&self) -> &BitBlast<I> {
        &self.0
    }

    /// True only when the payload is the accepted one, field for field.
    pub(crate) fn matches(&self, payload: &BitBlast<I>) -> bool {
        self.0.as_ref() == payload
    }

    pub(super) fn snapshot(&self) -> Arc<BitBlast<I>> {
        Arc::clone(&self.0)
    }

    pub(super) fn matches_snapshot(&self, payload: &Arc<BitBlast<I>>) -> bool {
        Arc::ptr_eq(&self.0, payload) || self.matches(payload)
    }
}

/// The check: a total function over the payload. Pass order: identity and
/// variable-table lengths; operand and root references in range; no gate with
/// identical or complementary operands; no gate depending on itself through
/// any path; one distinct variable per wire with every declared variable
/// used; the clause list equal, as a multiset, to the three definition
/// clauses of every gate plus one unit per non-constant root.
#[cfg(test)]
pub(crate) fn check_bit_blast<I: Clone + Eq>(
    payload: &BitBlast<I>,
) -> Result<AcceptedBitBlast<I>, BitBlastError> {
    match check_bit_blast_with(
        payload,
        &CheckControl::new(&crate::query::CheckLimits::default()),
    ) {
        Ok(accepted) => Ok(accepted),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(reason)) => panic!("checker stopped: {reason:?}"),
    }
}

pub(crate) fn preflight_storage(
    wires: usize,
    gates: usize,
    roots: usize,
    control: &CheckControl,
) -> Result<(), StopReason> {
    control.poll()?;
    let bytes = (|| {
        let capacity = wires.checked_mul(3)?.checked_add(roots)?;
        let clauses = gates.checked_mul(3)?.checked_add(roots)?;
        let expected = capacity.checked_mul(std::mem::size_of::<(ClauseKey, Origin)>())?;
        let slots =
            clauses.checked_mul(2 * std::mem::size_of::<usize>() + std::mem::size_of::<bool>())?;
        let claimed = wires.checked_mul(std::mem::size_of::<Option<u32>>())?;
        expected.checked_add(slots)?.checked_add(claimed)
    })();
    if bytes.is_none() {
        return control.exhaust(ResourceKind::Memory);
    }
    Ok(())
}

pub(crate) fn check_bit_blast_with_inner<I: Clone + Eq>(
    payload: &BitBlast<I>,
    control: &CheckControl,
) -> Result<AcceptedBitBlast<I>, ProducerFailure<BitBlastError>> {
    let resource = |error: WorkError| ProducerFailure::Stopped(error.stop(control));
    let mut work = Work::new(control, usize::MAX).map_err(resource)?;
    let wires = &payload.wires;
    let wire_count = wires.len() as u32;
    if payload.identities.len() != wires.len() {
        return Err((BitBlastError::IdentityCountMismatch {
            wires: wires.len(),
            identities: payload.identities.len(),
        })
        .into());
    }
    if payload.var_of.len() != wires.len() {
        return Err((BitBlastError::WireVariableLengthMismatch {
            wires: wires.len(),
            variables: payload.var_of.len(),
        })
        .into());
    }
    let mut gates = 0usize;
    for (index, wire) in wires.iter().enumerate() {
        work.step().map_err(resource)?;
        if let BitWire::And(left, right) = wire {
            gates += 1;
            for (operand, lit) in [(Operand::Left, *left), (Operand::Right, *right)] {
                if lit.wire >= wire_count {
                    return Err((BitBlastError::OperandOutOfWires {
                        wire: index as u32,
                        operand,
                        target: lit.wire,
                    })
                    .into());
                }
            }
            // The producer's reductions leave no gate with both fanins on the
            // same node, so the exact translation never holds one.
            if left.wire == right.wire {
                return Err((if left.negated == right.negated {
                    BitBlastError::IdenticalOperands { wire: index as u32 }
                } else {
                    BitBlastError::ComplementaryOperands { wire: index as u32 }
                })
                .into());
            }
        }
    }
    for (index, root) in payload.roots.iter().enumerate() {
        work.step().map_err(resource)?;
        if let BitRoot::Wire(lit) = root {
            if lit.wire >= wire_count {
                return Err((BitBlastError::RootOutOfWires {
                    root: index as u32,
                    target: lit.wire,
                })
                .into());
            }
        }
    }
    preflight_storage(wires.len(), gates, payload.roots.len(), control)
        .map_err(ProducerFailure::Stopped)?;
    if let Some(wire) = find_cycle(wires, &mut work).map_err(resource)? {
        return Err((BitBlastError::Cycle { wire }).into());
    }
    // Every wire owns exactly one variable and every declared variable is
    // used, so the declared count equals the wire count; compare before any
    // allocation sized by the declared count.
    if payload.num_vars != wire_count {
        return Err((BitBlastError::DeclaredVariableCountMismatch {
            wires: wire_count,
            declared: payload.num_vars,
        })
        .into());
    }
    let expected_capacity = wires
        .len()
        .checked_mul(3)
        .and_then(|count| count.checked_add(payload.roots.len()))
        .ok_or_else(|| resource(work.memory_error()))?;
    let mut expected_count = 0usize;
    for wire in wires {
        work.step().map_err(resource)?;
        if matches!(wire, BitWire::And(..)) {
            expected_count = expected_count
                .checked_add(3)
                .ok_or_else(|| resource(work.memory_error()))?;
        }
    }
    for root in &payload.roots {
        work.step().map_err(resource)?;
        if !matches!(root, BitRoot::True) {
            expected_count = expected_count
                .checked_add(1)
                .ok_or_else(|| resource(work.memory_error()))?;
        }
    }
    let mut expected: Vec<(ClauseKey, Origin)> =
        work.vector(expected_capacity).map_err(resource)?;
    let mut claimed: Vec<Option<u32>> = work
        .filled(payload.num_vars as usize, None)
        .map_err(resource)?;
    for (index, &variable) in payload.var_of.iter().enumerate() {
        work.step().map_err(resource)?;
        if variable >= payload.num_vars {
            return Err((BitBlastError::VariableBeyondDeclared {
                wire: index as u32,
                variable,
            })
            .into());
        }
        match claimed[variable as usize] {
            Some(other) => {
                return Err((BitBlastError::SharedVariable {
                    wire: index as u32,
                    other,
                })
                .into())
            }
            None => claimed[variable as usize] = Some(index as u32),
        }
    }
    for (variable, owner) in claimed.iter().enumerate() {
        work.step().map_err(resource)?;
        if owner.is_none() {
            return Err((BitBlastError::UnusedVariable {
                variable: variable as u32,
            })
            .into());
        }
    }

    for (index, wire) in wires.iter().enumerate() {
        work.step().map_err(resource)?;
        if let BitWire::And(left, right) = wire {
            let z = lit_of_var(payload.var_of[index], false);
            let a = operand_lit(payload, left);
            let b = operand_lit(payload, right);
            let gate = index as u32;
            let not_z = lit_of_var(payload.var_of[index], true);
            let not_a = flip(a);
            let not_b = flip(b);
            for clause in [&[not_z, a][..], &[not_z, b], &[z, not_a, not_b]] {
                let key =
                    ClauseKey::canonical(clause).expect("a gate clause has at most three literals");
                expected.push((key, Origin::Gate(gate)));
            }
        }
    }
    for (index, root) in payload.roots.iter().enumerate() {
        work.step().map_err(resource)?;
        let clause = match root {
            BitRoot::True => continue,
            BitRoot::False => ClauseKey::canonical(&[]),
            BitRoot::Wire(lit) => ClauseKey::canonical(&[operand_lit(payload, lit)]),
        };
        let key = clause.expect("a root clause has at most one literal");
        expected.push((key, Origin::Root(index as u32)));
    }

    drop(claimed);
    // The producer emits each gate's three clauses in wire order and then the root units, so the
    // payload usually lists the expected clauses slot by slot: equal lengths and equal clauses at
    // every position are a bijection, the same multiset the general match below establishes.
    if payload.clauses.len() == expected.len() {
        let mut aligned = true;
        for (clause, (key, _)) in payload.clauses.iter().zip(&expected) {
            work.step().map_err(resource)?;
            if ClauseKey::canonical(clause) != Some(*key) {
                aligned = false;
                break;
            }
        }
        if aligned {
            drop(expected);
            return AcceptedBitBlast::accept(payload, control).map_err(ProducerFailure::Stopped);
        }
    }
    let mut by_clause: IdentityHashMap<ClauseKey, usize> = IdentityHashMap::default();
    work.map(&mut by_clause, expected_count).map_err(resource)?;
    let mut next_slot = work.filled(expected_count, usize::MAX).map_err(resource)?;
    let mut chain_tail = work.filled(expected_count, usize::MAX).map_err(resource)?;
    let mut used = work.filled(expected_count, false).map_err(resource)?;
    // Slots of equal expected clauses form a chain in slot order; the head is the first unused slot.
    for (slot, (key, _)) in expected.iter().enumerate() {
        work.step().map_err(resource)?;
        match by_clause.entry(*key) {
            Entry::Vacant(entry) => {
                entry.insert(slot);
                chain_tail[slot] = slot;
            }
            Entry::Occupied(entry) => {
                let head = *entry.get();
                next_slot[chain_tail[head]] = slot;
                chain_tail[head] = slot;
            }
        }
    }
    for (index, clause) in payload.clauses.iter().enumerate() {
        work.step().map_err(resource)?;
        let mut matched = false;
        let key = ClauseKey::canonical(clause);
        let head = key.and_then(|key| by_clause.get(&key).copied());
        let mut slot = head.unwrap_or(usize::MAX);
        while slot != usize::MAX {
            if !used[slot] {
                used[slot] = true;
                matched = true;
                break;
            }
            slot = next_slot[slot];
        }
        if !matched {
            return Err((if head.is_some() {
                BitBlastError::DuplicateClause {
                    clause: index as u32,
                }
            } else {
                BitBlastError::ExtraClause {
                    clause: index as u32,
                }
            })
            .into());
        }
    }
    for (slot, (_, origin)) in expected.iter().enumerate() {
        work.step().map_err(resource)?;
        if !used[slot] {
            return Err((match origin {
                Origin::Gate(wire) => BitBlastError::MissingDefinition { wire: *wire },
                Origin::Root(root) => BitBlastError::MissingRootUnit { root: *root },
            })
            .into());
        }
    }
    drop((expected, by_clause, next_slot, chain_tail, used));
    AcceptedBitBlast::accept(payload, control).map_err(ProducerFailure::Stopped)
}

#[derive(Clone, Copy)]
enum Origin {
    Gate(u32),
    Root(u32),
}

/// A clause of at most three literals as a set: literal codes sorted by variable and polarity,
/// repeats dropped, unused positions `ClauseKey::EMPTY`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct ClauseKey([u64; 3]);

impl ClauseKey {
    const EMPTY: u64 = u64::MAX;

    /// The set of `literals`, or `None` when it has more than three members, so it matches no
    /// gate or root clause.
    fn canonical(literals: &[SatLiteral]) -> Option<Self> {
        let mut codes = [Self::EMPTY; 3];
        let mut len = 0;
        for literal in literals {
            let code = u64::from(literal.variable) << 1 | u64::from(literal.positive);
            let at = codes[..len].partition_point(|&other| other < code);
            if at < len && codes[at] == code {
                continue;
            }
            if len == codes.len() {
                return None;
            }
            codes.copy_within(at..len, at + 1);
            codes[at] = code;
            len += 1;
        }
        Some(Self(codes))
    }
}

fn lit_of_var(variable: u32, negated: bool) -> SatLiteral {
    SatLiteral {
        variable,
        positive: !negated,
    }
}

fn flip(lit: SatLiteral) -> SatLiteral {
    SatLiteral {
        positive: !lit.positive,
        ..lit
    }
}

fn operand_lit(payload: &BitBlast<impl Clone>, lit: &WireLit) -> SatLiteral {
    SatLiteral {
        variable: payload.var_of[lit.wire as usize],
        positive: !lit.negated,
    }
}

/// The first wire reached twice on one descent path, if any; an explicit
/// worklist descent in wire order, left operand first.
fn find_cycle(wires: &[BitWire], work: &mut Work<'_>) -> Result<Option<u32>, WorkError> {
    const WHITE: u8 = 0;
    const GRAY: u8 = 1;
    const BLACK: u8 = 2;
    let mut color = work.filled(wires.len(), WHITE)?;
    let mut stack: Vec<(usize, u8)> = work.vector(wires.len())?;
    for start in 0..wires.len() {
        work.step()?;
        if color[start] != WHITE {
            continue;
        }
        color[start] = GRAY;
        stack.push((start, 0));
        while let Some((wire, next)) = stack.pop() {
            work.step()?;
            if next >= 2 {
                color[wire] = BLACK;
                continue;
            }
            let target = match wires[wire] {
                BitWire::Input => {
                    color[wire] = BLACK;
                    continue;
                }
                BitWire::And(left, right) => {
                    if next == 0 {
                        left.wire as usize
                    } else {
                        right.wire as usize
                    }
                }
            };
            if color[target] == GRAY {
                return Ok(Some(target as u32));
            }
            if color[target] == WHITE {
                color[target] = GRAY;
            }
            work.grow(&mut stack, 2)?;
            stack.push((wire, next + 1));
            if color[target] == GRAY {
                stack.push((target, 0));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
#[path = "bitblast_tests.rs"]
mod tests;

#[cfg(not(test))]
pub(crate) use self::check_bit_blast_with_inner as check_bit_blast_with;

#[cfg(test)]
pub(crate) fn check_bit_blast_with<I: Clone + Eq>(
    payload: &BitBlast<I>,
    control: &CheckControl,
) -> Result<AcceptedBitBlast<I>, ProducerFailure<BitBlastError>> {
    stream_tests::capture(payload).expect("capture ordered CNF stream");
    crate::certify::bitblast_replay::capture_gate(payload).expect("capture gate replay artifact");
    check_bit_blast_with_inner(payload, control)
}
