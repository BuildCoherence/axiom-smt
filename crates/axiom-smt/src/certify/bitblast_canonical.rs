use super::hash::IdentityHashMap as HashMap;

use super::bitblast::{AcceptedBitBlast, BitRoot, BitWire, WireLit};
use super::bitblast_work::{Work, WorkError};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum CanonicalBit {
    Constant(bool),
    Wire { wire: usize, negated: bool },
}

impl CanonicalBit {
    pub(super) fn negate(self) -> Self {
        match self {
            Self::Constant(value) => Self::Constant(!value),
            Self::Wire { wire, negated } => Self::Wire {
                wire,
                negated: !negated,
            },
        }
    }
}

pub(super) type AndKey = (CanonicalBit, CanonicalBit);

pub(super) fn reduce_and(a: CanonicalBit, b: CanonicalBit) -> Result<CanonicalBit, AndKey> {
    use CanonicalBit::Constant;
    if a == Constant(false) || b == Constant(false) {
        return Ok(Constant(false));
    }
    if a == Constant(true) {
        return Ok(b);
    }
    if b == Constant(true) {
        return Ok(a);
    }
    if a == b {
        return Ok(a);
    }
    if a == b.negate() {
        return Ok(Constant(false));
    }
    Err(if a < b { (a, b) } else { (b, a) })
}

pub(super) fn reduce_two_level(
    a: CanonicalBit,
    b: CanonicalBit,
    mut children: impl FnMut(CanonicalBit) -> Option<AndKey>,
) -> Result<CanonicalBit, AndKey> {
    let pair = match reduce_and(a, b) {
        Ok(value) => return Ok(value),
        Err(pair) => pair,
    };
    for (gate, other) in [pair, (pair.1, pair.0)] {
        let CanonicalBit::Wire { negated, .. } = gate else {
            continue;
        };
        if let Some((left, right)) = children(gate) {
            if other == left.negate() || other == right.negate() {
                return Ok(if negated {
                    other
                } else {
                    CanonicalBit::Constant(false)
                });
            }
            if !negated && (other == left || other == right) {
                return Ok(gate);
            }
        }
    }
    Err(pair)
}

pub(super) struct CanonicalTable<'a> {
    pub(super) wires: Vec<CanonicalBit>,
    pub(super) pairs: HashMap<AndKey, CanonicalBit>,
    source: &'a [BitWire],
}

impl<'a> CanonicalTable<'a> {
    #[cfg(test)]
    pub(super) fn new<I: Clone + Eq>(accepted: &'a AcceptedBitBlast<I>) -> Self {
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        let mut work = Work::new(&control, 16_000_000).unwrap();
        Self::new_controlled(accepted, &mut work).unwrap()
    }

    pub(super) fn new_controlled<I: Clone + Eq>(
        accepted: &'a AcceptedBitBlast<I>,
        work: &mut Work<'_>,
    ) -> Result<Self, WorkError> {
        let payload = accepted.payload();
        work.reserve(payload.wires.len())?;
        let mut memo = work.filled(payload.wires.len(), None)?;
        let mut pairs = HashMap::default();
        // Three rows per gate, at most one per root. Compact graphs
        // generally have a distinct pair per gate. True roots can make
        // this estimate low, so keep fallible growth on insertion.
        let gates = payload.clauses.len().saturating_sub(payload.roots.len()) / 3;
        work.map(&mut pairs, gates)?;
        let mut stack = Vec::new();
        for start in 0..payload.wires.len() {
            work.grow(&mut stack, 1)?;
            stack.push((start, false));
            while let Some((wire, ready)) = stack.pop() {
                work.step()?;
                if memo[wire].is_some() {
                    continue;
                }
                let value = match payload.wires[wire] {
                    BitWire::Input => CanonicalBit::Wire {
                        wire,
                        negated: false,
                    },
                    BitWire::And(left, right) => {
                        let li = index(left.wire);
                        let ri = index(right.wire);
                        if !ready {
                            work.grow(&mut stack, 3)?;
                            stack.push((wire, true));
                            stack.push((ri, false));
                            stack.push((li, false));
                            continue;
                        }
                        let a =
                            signed(memo[li].expect("accepted acyclic left child"), left.negated);
                        let b = signed(
                            memo[ri].expect("accepted acyclic right child"),
                            right.negated,
                        );
                        let children = |gate| {
                            let CanonicalBit::Wire { wire, .. } = gate else {
                                return None;
                            };
                            let BitWire::And(left, right) = payload.wires[wire] else {
                                return None;
                            };
                            Some((
                                signed(memo[index(left.wire)]?, left.negated),
                                signed(memo[index(right.wire)]?, right.negated),
                            ))
                        };
                        match reduce_two_level(a, b, children) {
                            Ok(value) => value,
                            Err(key) => {
                                // Reserve first so one hash both finds and inserts the key.
                                work.map(&mut pairs, 1)?;
                                *pairs.entry(key).or_insert(CanonicalBit::Wire {
                                    wire,
                                    negated: false,
                                })
                            }
                        }
                    }
                };
                memo[wire] = Some(value);
            }
        }
        let mut wires = work.vector(memo.len())?;
        for value in memo {
            work.step()?;
            wires.push(value.expect("every accepted wire visited"));
        }
        Ok(Self {
            wires,
            pairs,
            source: &payload.wires,
        })
    }

    pub(super) fn children(&self, gate: CanonicalBit) -> Option<AndKey> {
        let CanonicalBit::Wire { wire, .. } = gate else {
            return None;
        };
        let BitWire::And(left, right) = *self.source.get(wire)? else {
            return None;
        };
        Some((
            signed(self.wires[index(left.wire)], left.negated),
            signed(self.wires[index(right.wire)], right.negated),
        ))
    }

    pub(super) fn root(&self, root: BitRoot) -> CanonicalBit {
        match root {
            BitRoot::True => CanonicalBit::Constant(true),
            BitRoot::False => CanonicalBit::Constant(false),
            BitRoot::Wire(WireLit { wire, negated }) => signed(self.wires[index(wire)], negated),
        }
    }
}

pub(super) fn index(value: u32) -> usize {
    usize::try_from(value).expect("wire and width indices fit the host address space")
}

pub(super) fn signed(value: CanonicalBit, negated: bool) -> CanonicalBit {
    if negated {
        value.negate()
    } else {
        value
    }
}

#[cfg(test)]
#[path = "bitblast_canonical_tests.rs"]
mod tests;
