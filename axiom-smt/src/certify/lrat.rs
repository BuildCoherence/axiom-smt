use super::hash::IdHashMap as HashMap;
#[cfg(test)]
use std::cell::Cell;

use super::schema::{
    AcceptedClauseId, AtomRef, CertificateError, Clause, Literal, SatClause, ScopeId, StepId,
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct ScopeMemberId(usize);

impl ScopeMemberId {
    pub(super) const fn new(index: usize) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ClauseValidity {
    Occurrence(ScopeMemberId),
    Scope(ScopeId),
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct RupWork {
    pub(super) scope_queries: u64,
    pub(super) clause_slot_lookups: u64,
    pub(super) candidate_literal_visits: u64,
    pub(super) hinted_literal_visits: u64,
    pub(super) packed_literals: u64,
    pub(super) hashed_atoms: u64,
}

#[cfg(test)]
impl RupWork {
    pub(super) const fn total(self) -> u64 {
        self.scope_queries
            + self.clause_slot_lookups
            + self.candidate_literal_visits
            + self.hinted_literal_visits
    }
}

const MAX_ATOM: u32 = u32::MAX >> 1;

// An atom ID with the polarity in the low bit.
#[derive(Clone, Copy, Eq, PartialEq)]
struct PackedLiteral(u32);

impl PackedLiteral {
    fn new(atom: u32, positive: bool) -> Self {
        Self(atom << 1 | u32::from(positive))
    }

    fn atom(self) -> u32 {
        self.0 >> 1
    }

    fn positive(self) -> bool {
        self.0 & 1 == 1
    }
}

// The most inline literals `PackedClause` holds in 24 bytes; a sixth would add eight bytes to every clause slot.
const INLINE_LITERALS: usize = 5;

enum PackedClause {
    Inline {
        literals: [PackedLiteral; INLINE_LITERALS],
        len: u8,
    },
    Long(Box<[PackedLiteral]>),
}

impl PackedClause {
    fn literals(&self) -> &[PackedLiteral] {
        match self {
            Self::Inline { literals, len } => &literals[..usize::from(*len)],
            Self::Long(literals) => literals,
        }
    }
}

impl From<Vec<PackedLiteral>> for PackedClause {
    fn from(packed: Vec<PackedLiteral>) -> Self {
        let mut literals = [PackedLiteral::new(0, false); INLINE_LITERALS];
        if packed.len() > literals.len() {
            return Self::Long(packed.into_boxed_slice());
        }
        literals[..packed.len()].copy_from_slice(&packed);
        Self::Inline {
            literals,
            len: packed.len() as u8,
        }
    }
}

pub(super) struct PreparedClauses(StepSlots);

struct ClauseSlot {
    clause: Option<PackedClause>,
    seen_at: u64,
}

impl ClauseSlot {
    fn literals(&self) -> &[PackedLiteral] {
        self.clause.as_ref().expect("live clause").literals()
    }
}

// The clause slots of one step; a step with a single clause holds its slot in place.
enum StepSlots {
    One(ClauseSlot),
    Many(Box<[ClauseSlot]>),
}

impl std::ops::Deref for StepSlots {
    type Target = [ClauseSlot];

    fn deref(&self) -> &[ClauseSlot] {
        match self {
            Self::One(slot) => std::slice::from_ref(slot),
            Self::Many(slots) => slots,
        }
    }
}

impl std::ops::DerefMut for StepSlots {
    fn deref_mut(&mut self) -> &mut [ClauseSlot] {
        match self {
            Self::One(slot) => std::slice::from_mut(slot),
            Self::Many(slots) => slots,
        }
    }
}

struct StepClauses {
    step: u32,
    clauses: StepSlots,
    live: usize,
    validity: ClauseValidity,
}

// A step without a remaining clause keeps only its clause count, which still tells a deleted clause from an absent one.
#[derive(Clone, Copy)]
enum StepEntry {
    Stored(u32),
    Released(u32),
}

const NO_ATOM: u32 = u32::MAX;
const _: () = assert!(MAX_ATOM < NO_ATOM);
// Table slots admitted per atom seen: headroom for variables that first appear ahead of index order, within eight bytes
// of table per atom.
const SAT_ATOM_SLOTS_PER_ATOM: usize = 2;
// Slots admitted before any atom is seen (4 KiB); without them the first variables of a certificate start in the map.
const SAT_ATOM_SLACK: usize = 1024;

pub(super) struct LratChecker {
    stream: u64,
    atoms: HashMap<AtomRef, u32>,
    // Atom IDs of SAT variables by variable index; `NO_ATOM` where `atoms` holds the ID or none is assigned.
    sat_atoms: Vec<u32>,
    steps: Vec<StepEntry>,
    stored: Vec<StepClauses>,
    assignment_stamps: Vec<u64>,
    assignment_values: Vec<bool>,
    literal_stamps: Vec<u64>,
    literal_polarities: Vec<bool>,
    assignment_epoch: u64,
    literal_epoch: u64,
    hint_epoch: u64,
    retained_literals: usize,
    #[cfg(test)]
    work: Cell<RupWork>,
}

enum ClauseValue {
    Satisfied,
    Falsified,
    Unit(PackedLiteral),
    NonUnit,
}

impl LratChecker {
    pub(super) fn new(stream: u64) -> Self {
        Self {
            stream,
            atoms: HashMap::default(),
            sat_atoms: Vec::new(),
            steps: Vec::new(),
            stored: Vec::new(),
            assignment_stamps: Vec::new(),
            assignment_values: Vec::new(),
            literal_stamps: Vec::new(),
            literal_polarities: Vec::new(),
            assignment_epoch: 0,
            literal_epoch: 0,
            hint_epoch: 0,
            retained_literals: 0,
            #[cfg(test)]
            work: Cell::new(RupWork::default()),
        }
    }

    pub(super) fn prepare_clauses(
        &mut self,
        clauses: &[Clause],
    ) -> Result<PreparedClauses, CertificateError> {
        self.prepare(clauses, |clause| clause.iter().copied())
    }

    /// [`Self::prepare_clauses`] of the SAT-variable clauses `clauses`, without building them as
    /// [`Clause`]s.
    pub(super) fn prepare_sat_clauses(
        &mut self,
        clauses: &[SatClause],
    ) -> Result<PreparedClauses, CertificateError> {
        self.prepare(clauses, |clause| {
            clause.iter().map(|literal| Literal {
                atom: AtomRef::SatVariable(literal.variable),
                positive: literal.positive,
            })
        })
    }

    fn prepare<'c, C, L>(
        &mut self,
        clauses: &'c [C],
        literals: impl Fn(&'c C) -> L,
    ) -> Result<PreparedClauses, CertificateError>
    where
        L: ExactSizeIterator<Item = Literal>,
    {
        if let [clause] = clauses {
            return Ok(PreparedClauses(StepSlots::One(
                self.pack_slot(literals(clause))?,
            )));
        }
        let mut slots = Vec::with_capacity(clauses.len());
        for clause in clauses {
            slots.push(self.pack_slot(literals(clause))?);
        }
        Ok(PreparedClauses(StepSlots::Many(slots.into_boxed_slice())))
    }

    fn pack_slot(
        &mut self,
        clause: impl ExactSizeIterator<Item = Literal>,
    ) -> Result<ClauseSlot, CertificateError> {
        Ok(ClauseSlot {
            clause: Some(self.pack_clause(clause)?),
            seen_at: 0,
        })
    }

    /// The atoms and polarities of `prepared`'s clauses, in order.
    #[cfg(test)]
    pub(super) fn literals_for_test(&self, prepared: &PreparedClauses) -> Vec<Vec<(u32, bool)>> {
        prepared
            .0
            .iter()
            .map(|slot| {
                slot.literals()
                    .iter()
                    .map(|literal| (literal.atom(), literal.positive()))
                    .collect()
            })
            .collect()
    }

    pub(super) fn register_step(
        &mut self,
        step: StepId,
        clauses: PreparedClauses,
        validity: ClauseValidity,
    ) {
        assert_eq!(
            usize::try_from(step.index()).ok(),
            Some(self.steps.len()),
            "LRAT step storage lost certificate order"
        );
        self.retained_literals += clauses
            .0
            .iter()
            .map(|slot| {
                slot.clause
                    .as_ref()
                    .expect("prepared clause")
                    .literals()
                    .len()
            })
            .sum::<usize>();
        if clauses.0.is_empty() {
            self.steps.push(StepEntry::Released(0));
            return;
        }
        let Ok(position) = u32::try_from(self.stored.len()) else {
            unreachable!("stored steps never outnumber certificate steps");
        };
        self.steps.push(StepEntry::Stored(position));
        self.stored.push(StepClauses {
            step: step.index(),
            live: clauses.0.len(),
            clauses: clauses.0,
            validity,
        });
    }

    pub(super) fn hint_validity(
        &self,
        clause: AcceptedClauseId,
        current: StepId,
    ) -> Result<ClauseValidity, CertificateError> {
        let (position, _) = self.clause_position(clause, current)?;
        Ok(self.stored[position].validity)
    }

    pub(super) fn empty_clause_validity(
        &self,
        clause: AcceptedClauseId,
        current: StepId,
    ) -> Result<ClauseValidity, CertificateError> {
        let (position, index) = self.clause_position(clause, current)?;
        let step = &self.stored[position];
        if step.clauses[index].literals().is_empty() {
            Ok(step.validity)
        } else {
            Err(CertificateError::FinalConflictExpected)
        }
    }

    pub(super) fn delete_clauses(&mut self, clauses: &[AcceptedClauseId]) {
        for &clause in clauses {
            let step = usize::try_from(clause.premise.step().index())
                .expect("accepted clause step fits usize");
            let index = usize::try_from(clause.index).expect("accepted clause index fits usize");
            let StepEntry::Stored(position) = self.steps[step] else {
                continue;
            };
            let stored = &mut self.stored[position as usize];
            if let Some(clause) = stored.clauses[index].clause.take() {
                self.retained_literals -= clause.literals().len();
                stored.live -= 1;
                if stored.live == 0 {
                    self.release_step(step);
                }
            }
        }
    }

    pub(super) fn delete_step(&mut self, step: StepId) {
        let Some(step) = usize::try_from(step.index()).ok() else {
            return;
        };
        let Some(&StepEntry::Stored(position)) = self.steps.get(step) else {
            return;
        };
        let stored = &mut self.stored[position as usize];
        for clause in stored.clauses.iter_mut() {
            if let Some(literals) = clause.clause.take() {
                self.retained_literals -= literals.literals().len();
            }
        }
        stored.live = 0;
        self.release_step(step);
    }

    fn release_step(&mut self, step: usize) {
        let StepEntry::Stored(position) = self.steps[step] else {
            return;
        };
        let Ok(count) = u32::try_from(self.stored[position as usize].clauses.len()) else {
            return;
        };
        self.steps[step] = StepEntry::Released(count);
        self.stored.swap_remove(position as usize);
        if let Some(moved) = self.stored.get(position as usize) {
            self.steps[moved.step as usize] = StepEntry::Stored(position);
        }
    }

    #[cfg(test)]
    pub(super) const fn retained_literal_count(&self) -> usize {
        self.retained_literals
    }

    #[cfg(test)]
    pub(super) fn stored_step_count(&self) -> usize {
        self.stored.len()
    }

    #[cfg(test)]
    pub(super) fn reset_work(&self) {
        self.work.set(RupWork::default());
    }

    #[cfg(test)]
    pub(super) fn work(&self) -> RupWork {
        self.work.get()
    }

    pub(super) fn check_rup(
        &mut self,
        current: StepId,
        candidate: &Clause,
        hints: &[AcceptedClauseId],
    ) -> Result<PreparedClauses, CertificateError> {
        let candidate = self.canonical_candidate(candidate)?;
        let hint_epoch = next_epoch(&mut self.hint_epoch)?;
        for &hint in hints {
            let (position, index) = self.clause_position(hint, current)?;
            let slot = &mut self.stored[position].clauses[index];
            if slot.seen_at == hint_epoch {
                return Err(CertificateError::RupHintDuplicate);
            }
            slot.seen_at = hint_epoch;
        }
        if hints.is_empty() {
            return Err(if candidate.is_empty() {
                CertificateError::RupEmptyClauseRequiresConflict
            } else {
                CertificateError::RupConflictExpected
            });
        }

        let assignment_epoch = next_epoch(&mut self.assignment_epoch)?;
        for &literal in &candidate {
            self.assign(literal.atom(), !literal.positive(), assignment_epoch);
        }
        for (position, &hint) in hints.iter().enumerate() {
            let value = {
                let (position, index) = self.clause_position(hint, current)?;
                self.evaluate_clause(
                    self.stored[position].clauses[index].literals(),
                    &self.assignment_stamps,
                    &self.assignment_values,
                    assignment_epoch,
                )
            };
            let position = u32::try_from(position).unwrap_or(u32::MAX);
            let is_last = usize::try_from(position)
                .ok()
                .is_some_and(|position| position + 1 == hints.len());
            match value {
                ClauseValue::Satisfied => {
                    return Err(CertificateError::RupHintSatisfied { position })
                }
                ClauseValue::Falsified if is_last => {
                    return Ok(PreparedClauses(StepSlots::One(ClauseSlot {
                        clause: Some(PackedClause::from(candidate)),
                        seen_at: 0,
                    })))
                }
                ClauseValue::Falsified => {
                    return Err(CertificateError::RupConflictBeforeEnd { position })
                }
                ClauseValue::Unit(_) if is_last && candidate.is_empty() => {
                    return Err(CertificateError::RupEmptyClauseRequiresConflict)
                }
                ClauseValue::Unit(_) if is_last => {
                    return Err(CertificateError::RupConflictExpected)
                }
                ClauseValue::Unit(literal) => {
                    self.assign(literal.atom(), literal.positive(), assignment_epoch)
                }
                ClauseValue::NonUnit => {
                    if self.later_hint_is_ready(
                        current,
                        hints,
                        usize::try_from(position).expect("hint position fits usize") + 1,
                        assignment_epoch,
                    )? {
                        return Err(CertificateError::RupChainReordered { position });
                    }
                    return Err(CertificateError::RupHintNotUnit { position });
                }
            }
        }
        Err(CertificateError::RupConflictExpected)
    }

    fn later_hint_is_ready(
        &self,
        current: StepId,
        hints: &[AcceptedClauseId],
        start: usize,
        assignment_epoch: u64,
    ) -> Result<bool, CertificateError> {
        for &hint in &hints[start..] {
            let (position, index) = self.clause_position(hint, current)?;
            if matches!(
                self.evaluate_clause(
                    self.stored[position].clauses[index].literals(),
                    &self.assignment_stamps,
                    &self.assignment_values,
                    assignment_epoch,
                ),
                ClauseValue::Unit(_) | ClauseValue::Falsified
            ) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn canonical_candidate(
        &mut self,
        clause: &Clause,
    ) -> Result<Vec<PackedLiteral>, CertificateError> {
        let literal_epoch = next_epoch(&mut self.literal_epoch)?;
        let mut packed = Vec::with_capacity(clause.len());
        for &literal in clause.iter() {
            #[cfg(test)]
            self.note_candidate_literal();
            let literal = self.pack_literal(literal)?;
            let atom = usize::try_from(literal.atom()).expect("interned atom fits usize");
            if self.literal_stamps[atom] == literal_epoch {
                return Err(if self.literal_polarities[atom] == literal.positive() {
                    CertificateError::RupDuplicateLiteral
                } else {
                    CertificateError::RupTautologicalClause
                });
            }
            self.literal_stamps[atom] = literal_epoch;
            self.literal_polarities[atom] = literal.positive();
            packed.push(literal);
        }
        Ok(packed)
    }

    fn pack_clause(
        &mut self,
        clause: impl ExactSizeIterator<Item = Literal>,
    ) -> Result<PackedClause, CertificateError> {
        let len = clause.len();
        if len > INLINE_LITERALS {
            let mut packed = Vec::with_capacity(len);
            for literal in clause {
                packed.push(self.pack_literal(literal)?);
            }
            return Ok(PackedClause::Long(packed.into_boxed_slice()));
        }
        let mut literals = [PackedLiteral::new(0, false); INLINE_LITERALS];
        for (packed, literal) in literals.iter_mut().zip(clause) {
            *packed = self.pack_literal(literal)?;
        }
        Ok(PackedClause::Inline {
            literals,
            len: len as u8,
        })
    }

    fn pack_literal(&mut self, literal: Literal) -> Result<PackedLiteral, CertificateError> {
        #[cfg(test)]
        self.note_packed_literal();
        let atom = match literal.atom {
            AtomRef::SatVariable(variable) => self.sat_atom(variable)?,
            atom => self.hashed_atom(atom)?,
        };
        Ok(PackedLiteral::new(atom, literal.positive))
    }

    fn sat_atom(&mut self, variable: u32) -> Result<u32, CertificateError> {
        let index = variable as usize;
        match self.sat_atoms.get(index) {
            Some(&atom) if atom != NO_ATOM => return Ok(atom),
            _ => {}
        }
        // The table stays proportional to the atoms seen, whatever variable a certificate names.
        if index >= SAT_ATOM_SLOTS_PER_ATOM * self.assignment_stamps.len() + SAT_ATOM_SLACK {
            return self.hashed_atom(AtomRef::SatVariable(variable));
        }
        #[cfg(test)]
        self.note_hashed_atom();
        let atom = match self.atoms.remove(&AtomRef::SatVariable(variable)) {
            Some(atom) => atom,
            None => self.new_atom()?,
        };
        if self.sat_atoms.len() <= index {
            self.sat_atoms.resize(index + 1, NO_ATOM);
        }
        self.sat_atoms[index] = atom;
        Ok(atom)
    }

    fn hashed_atom(&mut self, atom: AtomRef) -> Result<u32, CertificateError> {
        #[cfg(test)]
        self.note_hashed_atom();
        if let Some(&known) = self.atoms.get(&atom) {
            return Ok(known);
        }
        let fresh = self.new_atom()?;
        self.atoms.insert(atom, fresh);
        Ok(fresh)
    }

    fn new_atom(&mut self) -> Result<u32, CertificateError> {
        let atom = next_atom_id(self.assignment_stamps.len())?;
        self.assignment_stamps.push(0);
        self.assignment_values.push(false);
        self.literal_stamps.push(0);
        self.literal_polarities.push(false);
        Ok(atom)
    }

    fn assign(&mut self, atom: u32, value: bool, epoch: u64) {
        let atom = usize::try_from(atom).expect("interned atom fits usize");
        self.assignment_stamps[atom] = epoch;
        self.assignment_values[atom] = value;
    }

    fn clause_position(
        &self,
        clause: AcceptedClauseId,
        current: StepId,
    ) -> Result<(usize, usize), CertificateError> {
        #[cfg(test)]
        self.note_clause_slot_lookup();
        if clause.premise.stream() != self.stream {
            return Err(CertificateError::RupHintStale);
        }
        if clause.premise.step().index() >= current.index() {
            return Err(CertificateError::ForwardPremise);
        }
        let entry = usize::try_from(clause.premise.step().index())
            .ok()
            .and_then(|step| self.steps.get(step))
            .ok_or(CertificateError::RupHintMissing)?;
        match *entry {
            StepEntry::Released(count) if clause.index < count => {
                Err(CertificateError::RupHintDeleted)
            }
            StepEntry::Released(_) => Err(CertificateError::RupHintMissing),
            StepEntry::Stored(position) => {
                let position = position as usize;
                let (index, slot) = usize::try_from(clause.index)
                    .ok()
                    .and_then(|index| Some((index, self.stored[position].clauses.get(index)?)))
                    .ok_or(CertificateError::RupHintMissing)?;
                if slot.clause.is_none() {
                    Err(CertificateError::RupHintDeleted)
                } else {
                    Ok((position, index))
                }
            }
        }
    }

    fn evaluate_clause(
        &self,
        clause: &[PackedLiteral],
        stamps: &[u64],
        values: &[bool],
        epoch: u64,
    ) -> ClauseValue {
        let mut unit = None;
        for &literal in clause {
            #[cfg(test)]
            self.note_hinted_literal();
            let atom = usize::try_from(literal.atom()).expect("interned atom fits usize");
            if stamps[atom] != epoch {
                if unit.is_some_and(|other: PackedLiteral| other != literal) {
                    return ClauseValue::NonUnit;
                }
                unit = Some(literal);
            } else if values[atom] == literal.positive() {
                return ClauseValue::Satisfied;
            }
        }
        unit.map_or(ClauseValue::Falsified, ClauseValue::Unit)
    }

    #[cfg(test)]
    fn note_clause_slot_lookup(&self) {
        let mut work = self.work.get();
        work.clause_slot_lookups += 1;
        self.work.set(work);
    }

    #[cfg(test)]
    fn note_packed_literal(&self) {
        let mut work = self.work.get();
        work.packed_literals += 1;
        self.work.set(work);
    }

    #[cfg(test)]
    fn sat_atom_slots(&self) -> usize {
        self.sat_atoms.len()
    }

    #[cfg(test)]
    fn clause_allocations(&self) -> usize {
        self.stored
            .iter()
            .map(|step| {
                usize::from(matches!(&step.clauses, StepSlots::Many(slots) if !slots.is_empty()))
                    + step
                        .clauses
                        .iter()
                        .filter(|slot| matches!(slot.clause, Some(PackedClause::Long(_))))
                        .count()
            })
            .sum()
    }

    #[cfg(test)]
    fn note_hashed_atom(&self) {
        let mut work = self.work.get();
        work.hashed_atoms += 1;
        self.work.set(work);
    }

    #[cfg(test)]
    fn note_candidate_literal(&self) {
        let mut work = self.work.get();
        work.candidate_literal_visits += 1;
        self.work.set(work);
    }

    #[cfg(test)]
    fn note_hinted_literal(&self) {
        let mut work = self.work.get();
        work.hinted_literal_visits += 1;
        self.work.set(work);
    }
}

fn next_epoch(epoch: &mut u64) -> Result<u64, CertificateError> {
    *epoch = epoch
        .checked_add(1)
        .ok_or(CertificateError::RupTimestampExhausted)?;
    Ok(*epoch)
}

fn next_atom_id(atoms_seen: usize) -> Result<u32, CertificateError> {
    u32::try_from(atoms_seen)
        .ok()
        .filter(|&atom| atom <= MAX_ATOM)
        .ok_or(CertificateError::RupAtomIdentityExhausted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::schema::{AcceptedStepId, FreshAtomId};

    const VARIABLES: usize = 3;

    #[test]
    fn lrat_identity_tables_use_internal_identity_hashing() {
        use std::hash::BuildHasher;
        assert_eq!(LratChecker::new(31).atoms.hasher().hash_one(0u64), 0);
    }

    #[test]
    fn repeated_premise_literals_preserve_ordered_unit_propagation() {
        for opposite in [false, true] {
            let stream = 31;
            let mut checker = LratChecker::new(stream);
            let clauses = [
                vec![
                    fresh_literal(0, true),
                    fresh_literal(0, !opposite),
                    fresh_literal(1, true),
                ]
                .into_boxed_slice(),
                vec![fresh_literal(0, false), fresh_literal(1, true)].into_boxed_slice(),
            ];
            for (index, clause) in clauses.iter().enumerate() {
                let packed = checker
                    .prepare_clauses(std::slice::from_ref(clause))
                    .unwrap();
                checker.register_step(
                    StepId::new(index as u32),
                    packed,
                    ClauseValidity::Scope(ScopeId::FULL),
                );
            }
            let candidate = vec![fresh_literal(1, true)].into_boxed_slice();
            let hints = [0, 1].map(|step| {
                AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), 0)
            });
            let result = checker
                .check_rup(StepId::new(2), &candidate, &hints)
                .map(drop);
            assert_eq!(
                result,
                if opposite {
                    Err(CertificateError::RupChainReordered { position: 0 })
                } else {
                    Ok(())
                }
            );
        }
    }

    #[test]
    fn mixed_width_step_preserves_surviving_clauses_after_deletion() {
        let stream = 43;
        let mut checker = LratChecker::new(stream);
        let clauses = [
            Box::<[Literal]>::default(),
            vec![fresh_literal(0, true)].into_boxed_slice(),
            vec![fresh_literal(0, false), fresh_literal(1, true)].into_boxed_slice(),
            vec![
                fresh_literal(1, false),
                fresh_literal(2, true),
                fresh_literal(3, true),
            ]
            .into_boxed_slice(),
        ];
        let packed = checker.prepare_clauses(&clauses).unwrap();
        let validity = ClauseValidity::Occurrence(ScopeMemberId::new(7));
        checker.register_step(StepId::new(0), packed, validity);
        let handles = [0, 1, 2, 3]
            .map(|index| AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(0)), index));
        let current = StepId::new(1);
        let candidate = vec![fresh_literal(1, true)].into_boxed_slice();
        assert_eq!(checker.retained_literal_count(), 6);
        assert_eq!(
            checker.empty_clause_validity(handles[0], current),
            Ok(validity)
        );
        assert_eq!(
            checker.empty_clause_validity(handles[1], current),
            Err(CertificateError::FinalConflictExpected)
        );
        assert_eq!(
            checker
                .check_rup(current, &candidate, &handles[1..3])
                .map(drop),
            Ok(())
        );
        checker.delete_clauses(&[handles[3]]);
        assert_eq!(checker.retained_literal_count(), 3);
        assert_eq!(checker.hint_validity(handles[2], current), Ok(validity));
        assert_eq!(
            checker
                .check_rup(current, &candidate, &handles[1..3])
                .map(drop),
            Ok(())
        );
        checker.delete_clauses(&[handles[1]]);
        assert_eq!(checker.retained_literal_count(), 2);
        assert_eq!(
            checker
                .check_rup(current, &candidate, &handles[1..3])
                .map(drop),
            Err(CertificateError::RupHintDeleted)
        );
        checker.delete_step(StepId::new(0));
        assert_eq!(checker.retained_literal_count(), 0);
        assert_eq!(
            checker.empty_clause_validity(handles[0], current),
            Err(CertificateError::RupHintDeleted)
        );
        assert_eq!(
            checker.hint_validity(handles[2], current),
            Err(CertificateError::RupHintDeleted)
        );
    }

    #[test]
    fn clause_validity_is_read_from_the_hinted_step() {
        let stream = 77;
        let mut checker = LratChecker::new(stream);
        let validities = [
            ClauseValidity::Occurrence(ScopeMemberId::new(11)),
            ClauseValidity::Scope(ScopeId::new(5)),
            ClauseValidity::Occurrence(ScopeMemberId::new(12)),
            ClauseValidity::Scope(ScopeId::new(6)),
            ClauseValidity::Scope(ScopeId::new(7)),
        ];
        let empty = Box::<[Literal]>::default;
        let wide = |width: u32| {
            (0..width)
                .map(|atom| fresh_literal(atom, true))
                .collect::<Box<[Literal]>>()
        };
        let steps = [
            vec![empty(), wide(3)],
            vec![wide(1), empty()],
            vec![wide(4)],
            vec![],
            vec![empty()],
        ];
        for (step, (clauses, validity)) in steps.iter().zip(validities).enumerate() {
            let packed = checker.prepare_clauses(clauses).unwrap();
            checker.register_step(StepId::new(step as u32), packed, validity);
        }
        let handle = |step: u32, index: u32| {
            AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), index)
        };
        let current = StepId::new(9);
        assert_eq!(
            checker.hint_validity(handle(0, 1), current),
            Ok(validities[0])
        );
        assert_eq!(
            checker.hint_validity(handle(1, 0), current),
            Ok(validities[1])
        );
        assert_eq!(
            checker.hint_validity(handle(2, 0), current),
            Ok(validities[2])
        );
        assert_eq!(
            checker.empty_clause_validity(handle(0, 0), current),
            Ok(validities[0])
        );
        assert_eq!(
            checker.empty_clause_validity(handle(1, 1), current),
            Ok(validities[1])
        );
        assert_eq!(
            checker.empty_clause_validity(handle(4, 0), current),
            Ok(validities[4])
        );
        assert_eq!(
            checker.empty_clause_validity(handle(1, 0), current),
            Err(CertificateError::FinalConflictExpected)
        );
        assert_eq!(
            checker.hint_validity(handle(3, 0), current),
            Err(CertificateError::RupHintMissing)
        );
        checker.delete_clauses(&[handle(1, 1)]);
        assert_eq!(
            checker.empty_clause_validity(handle(1, 1), current),
            Err(CertificateError::RupHintDeleted)
        );
        assert_eq!(
            checker.hint_validity(handle(1, 0), current),
            Ok(validities[1])
        );
    }

    #[test]
    fn bounded_rup_checker_is_sound_by_bruteforce() {
        let clauses = canonical_clauses();
        for size in 0..=4 {
            visit_databases(&clauses, size, 0, &mut Vec::new(), &mut |database| {
                check_database(database, &clauses);
            });
        }
    }

    #[test]
    fn generated_valid_chains_reject_every_mutation_class() {
        for links in [2, 4, 16, 64] {
            check_mutated_chain(links);
        }
    }

    #[test]
    fn deleted_clause_literals_are_reclaimed_across_a_long_trace() {
        const STEPS: u32 = 10_000;
        const WIDTH: u32 = 256;

        let stream = 23;
        let clause = (0..WIDTH)
            .map(|atom| fresh_literal(atom, atom % 2 == 0))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let mut checker = LratChecker::new(stream);
        for step in 0..STEPS {
            let packed = checker
                .prepare_clauses(std::slice::from_ref(&clause))
                .unwrap();
            checker.register_step(
                StepId::new(step),
                packed,
                ClauseValidity::Scope(ScopeId::FULL),
            );
            assert_eq!(checker.retained_literal_count(), WIDTH as usize);
            if step % 2 == 0 {
                checker.delete_clauses(&[AcceptedClauseId::new(
                    AcceptedStepId::new(stream, StepId::new(step)),
                    0,
                )]);
            } else {
                checker.delete_step(StepId::new(step));
            }
            assert_eq!(checker.retained_literal_count(), 0);
        }
    }

    #[test]
    fn fully_deleted_steps_release_their_clause_storage() {
        const STEPS: u32 = 10_000;

        let stream = 29;
        let mut checker = LratChecker::new(stream);
        let unit = [vec![fresh_literal(0, true)].into_boxed_slice()];
        let kept = checker.prepare_clauses(&unit).unwrap();
        checker.register_step(StepId::new(0), kept, ClauseValidity::Scope(ScopeId::FULL));
        for step in 1..=STEPS {
            let clauses = [
                vec![fresh_literal(step, true), fresh_literal(0, false)].into_boxed_slice(),
                (0..4).map(|atom| fresh_literal(atom, true)).collect(),
            ];
            let packed = checker.prepare_clauses(&clauses).unwrap();
            checker.register_step(
                StepId::new(step),
                packed,
                ClauseValidity::Scope(ScopeId::FULL),
            );
            let handle = |index| {
                AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), index)
            };
            assert_eq!(checker.stored_step_count(), 2);
            if step % 2 == 0 {
                checker.delete_clauses(&[handle(1)]);
                assert_eq!(checker.stored_step_count(), 2);
                checker.delete_clauses(&[handle(0)]);
            } else {
                checker.delete_step(StepId::new(step));
            }
            assert_eq!(checker.stored_step_count(), 1);
            assert_eq!(checker.retained_literal_count(), 1);
        }
        let current = StepId::new(STEPS + 1);
        let unit = AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(0)), 0);
        assert_eq!(
            checker.hint_validity(unit, current),
            Ok(ClauseValidity::Scope(ScopeId::FULL))
        );
    }

    #[test]
    fn released_steps_keep_deleted_and_missing_hints_distinct() {
        let stream = 37;
        let mut checker = LratChecker::new(stream);
        let wide = |width: u32| {
            (0..width)
                .map(|atom| fresh_literal(atom, true))
                .collect::<Box<[Literal]>>()
        };
        let steps = [vec![wide(1), wide(3), wide(2)], vec![], vec![wide(2)]];
        for (step, clauses) in steps.iter().enumerate() {
            let packed = checker.prepare_clauses(clauses).unwrap();
            checker.register_step(
                StepId::new(step as u32),
                packed,
                ClauseValidity::Scope(ScopeId::FULL),
            );
        }
        let handle = |step: u32, index: u32| {
            AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), index)
        };
        let current = StepId::new(3);
        checker.delete_clauses(&[handle(0, 2), handle(0, 0), handle(0, 1)]);
        checker.delete_step(StepId::new(2));
        assert_eq!(checker.retained_literal_count(), 0);
        for index in 0..3 {
            assert_eq!(
                checker.hint_validity(handle(0, index), current),
                Err(CertificateError::RupHintDeleted)
            );
            assert_eq!(
                checker.empty_clause_validity(handle(0, index), current),
                Err(CertificateError::RupHintDeleted)
            );
        }
        for missing in [
            handle(0, 3),
            handle(0, u32::MAX),
            handle(1, 0),
            handle(2, 1),
        ] {
            assert_eq!(
                checker.hint_validity(missing, current),
                Err(CertificateError::RupHintMissing)
            );
        }
        assert_eq!(
            checker.hint_validity(handle(2, 0), current),
            Err(CertificateError::RupHintDeleted)
        );
        assert_eq!(
            checker.hint_validity(handle(2, 0), StepId::new(2)),
            Err(CertificateError::ForwardPremise)
        );
        let candidate = wide(1);
        assert_eq!(
            checker
                .check_rup(current, &candidate, &[handle(0, 0)])
                .map(drop),
            Err(CertificateError::RupHintDeleted)
        );
        checker.delete_step(StepId::new(0));
        checker.delete_step(StepId::new(1));
        checker.delete_step(StepId::new(9));
        checker.delete_clauses(&[handle(0, 1)]);
        assert_eq!(checker.retained_literal_count(), 0);
        assert_eq!(checker.stored_step_count(), 0);
    }

    fn sat_literal(variable: u32, positive: bool) -> Literal {
        Literal {
            atom: AtomRef::SatVariable(variable),
            positive,
        }
    }

    fn register_clause(checker: &mut LratChecker, step: u32, clause: Vec<Literal>) {
        let packed = checker
            .prepare_clauses(&[clause.into_boxed_slice()])
            .unwrap();
        checker.register_step(
            StepId::new(step),
            packed,
            ClauseValidity::Scope(ScopeId::FULL),
        );
    }

    #[test]
    fn short_single_clause_steps_need_no_separate_allocation() {
        let stream = 79;
        let mut checker = LratChecker::new(stream);
        let handle =
            |step| AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), 0);
        for (step, positive) in [true, false, true, false].into_iter().enumerate() {
            register_clause(
                &mut checker,
                step as u32,
                vec![sat_literal(step as u32, positive)],
            );
        }
        register_clause(
            &mut checker,
            4,
            vec![
                sat_literal(0, false),
                sat_literal(1, true),
                sat_literal(2, false),
                sat_literal(3, true),
                sat_literal(4, true),
            ],
        );
        register_clause(&mut checker, 5, Vec::new());
        assert_eq!(checker.retained_literal_count(), 9);
        let candidate = vec![sat_literal(4, true)].into_boxed_slice();
        let hints = [0, 1, 2, 3, 4].map(handle);
        assert_eq!(
            checker
                .check_rup(StepId::new(6), &candidate, &hints)
                .map(drop),
            Ok(())
        );
        let flipped = vec![sat_literal(4, false)].into_boxed_slice();
        assert_eq!(
            checker
                .check_rup(StepId::new(6), &flipped, &hints)
                .map(drop),
            Err(CertificateError::RupHintSatisfied { position: 4 })
        );
        assert_eq!(checker.clause_allocations(), 0);

        register_clause(
            &mut checker,
            6,
            (0..6).map(|variable| sat_literal(variable, true)).collect(),
        );
        assert_eq!(checker.clause_allocations(), 1);
        let packed = checker
            .prepare_clauses(&[
                vec![sat_literal(0, true)].into_boxed_slice(),
                vec![sat_literal(1, false), sat_literal(2, true)].into_boxed_slice(),
            ])
            .unwrap();
        checker.register_step(StepId::new(7), packed, ClauseValidity::Scope(ScopeId::FULL));
        assert_eq!(checker.clause_allocations(), 2);
        checker.delete_step(StepId::new(6));
        checker.delete_step(StepId::new(7));
        assert_eq!(checker.clause_allocations(), 0);
    }

    #[test]
    fn packed_literals_keep_atom_and_polarity_up_to_the_atom_limit() {
        for atom in [0, 1, 2, MAX_ATOM - 1, MAX_ATOM] {
            for positive in [false, true] {
                let literal = PackedLiteral::new(atom, positive);
                assert_eq!((literal.atom(), literal.positive()), (atom, positive));
            }
        }
        assert!(PackedLiteral::new(3, true) != PackedLiteral::new(3, false));
        assert!(PackedLiteral::new(3, true) != PackedLiteral::new(4, true));
    }

    #[test]
    fn atom_identities_end_at_the_last_one_a_packed_literal_holds() {
        const LAST: u32 = (1 << 31) - 1;
        assert_eq!(next_atom_id(0), Ok(0));
        assert_eq!(next_atom_id(LAST as usize), Ok(LAST));
        for refused in [LAST as usize + 1, u32::MAX as usize, usize::MAX] {
            assert_eq!(
                next_atom_id(refused),
                Err(CertificateError::RupAtomIdentityExhausted)
            );
        }
    }

    #[test]
    fn sat_variable_atoms_are_hashed_at_most_once() {
        let stream = 71;
        let mut checker = LratChecker::new(stream);
        let handle =
            |step| AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), 0);
        register_clause(
            &mut checker,
            0,
            vec![sat_literal(0, true), sat_literal(1, true)],
        );
        register_clause(
            &mut checker,
            1,
            vec![sat_literal(0, false), sat_literal(1, true)],
        );
        let candidate = vec![sat_literal(1, true)].into_boxed_slice();
        checker.reset_work();
        checker
            .check_rup(StepId::new(2), &candidate, &[handle(0), handle(1)])
            .unwrap();
        assert_eq!(checker.work().packed_literals, 1);
        assert_eq!(checker.work().hashed_atoms, 0);
    }

    #[test]
    fn sparse_sat_variable_atoms_keep_their_identity_in_bounded_storage() {
        const FAR: u32 = u32::MAX - 1;
        let stream = 73;
        let mut checker = LratChecker::new(stream);
        let handle =
            |step| AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), 0);
        register_clause(&mut checker, 0, vec![sat_literal(5_000, true)]);
        register_clause(
            &mut checker,
            1,
            vec![sat_literal(FAR, true), sat_literal(0, true)],
        );
        register_clause(
            &mut checker,
            2,
            vec![sat_literal(FAR, false), sat_literal(0, true)],
        );
        let mut step = 3;
        for variable in 1..3_000 {
            register_clause(&mut checker, step, vec![sat_literal(variable, true)]);
            step += 1;
        }
        let current = StepId::new(step);
        for (candidate, hints, expected) in [
            (vec![sat_literal(5_000, true)], vec![handle(0)], Ok(())),
            (
                vec![sat_literal(0, true)],
                vec![handle(1), handle(2)],
                Ok(()),
            ),
            (
                vec![sat_literal(FAR, true), sat_literal(FAR, true)],
                vec![handle(1)],
                Err(CertificateError::RupDuplicateLiteral),
            ),
            (
                vec![sat_literal(FAR, true), sat_literal(FAR, false)],
                vec![handle(1)],
                Err(CertificateError::RupTautologicalClause),
            ),
            (
                vec![sat_literal(5_000, true), sat_literal(5_000, false)],
                vec![handle(0)],
                Err(CertificateError::RupTautologicalClause),
            ),
        ] {
            assert_eq!(
                checker
                    .check_rup(current, &candidate.into_boxed_slice(), &hints)
                    .map(drop),
                expected
            );
        }
        assert!(checker.sat_atom_slots() <= 16_384);
    }

    #[test]
    fn sat_variable_table_admits_exactly_the_variables_below_its_bound() {
        let mut checker = LratChecker::new(77);
        // Every clause adds one atom, so the table admits variables below 1,024, then 1,026, then 1,028.
        for (step, (variable, slots)) in [(1_024, 0), (1_026, 0), (1_027, 1_028)]
            .into_iter()
            .enumerate()
        {
            register_clause(&mut checker, step as u32, vec![sat_literal(variable, true)]);
            assert_eq!(checker.sat_atom_slots(), slots);
        }
    }

    #[test]
    fn releasing_a_step_keeps_every_other_step_addressable() {
        const STEPS: u32 = 9;

        let stream = 41;
        for released in 0..STEPS {
            let mut checker = LratChecker::new(stream);
            for step in 0..STEPS {
                let clauses = [
                    vec![fresh_literal(step, false), fresh_literal(step + 1, true)]
                        .into_boxed_slice(),
                    vec![fresh_literal(100 + step, true)].into_boxed_slice(),
                ];
                let packed = checker.prepare_clauses(&clauses).unwrap();
                checker.register_step(
                    StepId::new(step),
                    packed,
                    ClauseValidity::Scope(ScopeId::new(step)),
                );
            }
            let handle = |step: u32, index: u32| {
                AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), index)
            };
            let current = StepId::new(STEPS);
            checker.delete_step(StepId::new(released));
            for step in 0..STEPS {
                let expected = if step == released {
                    Err(CertificateError::RupHintDeleted)
                } else {
                    Ok(ClauseValidity::Scope(ScopeId::new(step)))
                };
                assert_eq!(checker.hint_validity(handle(step, 0), current), expected);
                assert_eq!(checker.hint_validity(handle(step, 1), current), expected);
                let candidate = vec![fresh_literal(100 + step, true)].into_boxed_slice();
                assert_eq!(
                    checker
                        .check_rup(current, &candidate, &[handle(step, 1)])
                        .map(drop),
                    expected.map(|_| ())
                );
                let implication = vec![fresh_literal(step, false), fresh_literal(step + 1, true)]
                    .into_boxed_slice();
                assert_eq!(
                    checker
                        .check_rup(current, &implication, &[handle(step, 0)])
                        .map(drop),
                    expected.map(|_| ())
                );
                if step != released {
                    assert_eq!(
                        checker
                            .check_rup(current, &candidate, &[handle(step, 1), handle(step, 1)])
                            .map(drop),
                        Err(CertificateError::RupHintDuplicate)
                    );
                }
            }
            assert_eq!(checker.stored_step_count(), STEPS as usize - 1);
        }
    }

    fn check_mutated_chain(links: u32) {
        let stream = u64::from(100 + links);
        let candidate = vec![fresh_literal(0, true)].into_boxed_slice();
        let mut clauses =
            vec![vec![fresh_literal(0, true), fresh_literal(1, true)].into_boxed_slice()];
        for atom in 1..links {
            clauses.push(
                vec![fresh_literal(atom, false), fresh_literal(atom + 1, true)].into_boxed_slice(),
            );
        }
        clauses.push(vec![fresh_literal(links, false), fresh_literal(0, true)].into_boxed_slice());
        clauses.push(vec![fresh_literal(links + 1, true)].into_boxed_slice());

        let mut checker = LratChecker::new(stream);
        for (index, clause) in clauses.iter().enumerate() {
            let packed = checker
                .prepare_clauses(std::slice::from_ref(clause))
                .unwrap();
            checker.register_step(
                StepId::new(u32::try_from(index).unwrap()),
                packed,
                ClauseValidity::Scope(ScopeId::FULL),
            );
        }
        let current = StepId::new(u32::try_from(clauses.len()).unwrap());
        let valid = (0..=links)
            .map(|step| AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(step)), 0))
            .collect::<Vec<_>>();
        checker.check_rup(current, &candidate, &valid).unwrap();

        let middle = usize::try_from(links / 2).unwrap();
        let mut dropped = valid.clone();
        dropped.remove(middle);
        assert!(checker.check_rup(current, &candidate, &dropped).is_err());

        let mut reordered = valid.clone();
        reordered.swap(0, 1);
        assert!(checker.check_rup(current, &candidate, &reordered).is_err());

        let mut duplicated = valid.clone();
        duplicated.insert(middle, duplicated[middle]);
        assert!(checker.check_rup(current, &candidate, &duplicated).is_err());

        let mut replaced = valid.clone();
        replaced[middle] =
            AcceptedClauseId::new(AcceptedStepId::new(stream, StepId::new(links + 1)), 0);
        assert!(checker.check_rup(current, &candidate, &replaced).is_err());

        let flipped = vec![fresh_literal(0, false)].into_boxed_slice();
        assert!(checker.check_rup(current, &flipped, &valid).is_err());
    }

    fn fresh_literal(atom: u32, positive: bool) -> Literal {
        Literal {
            atom: AtomRef::Fresh(FreshAtomId::new(atom)),
            positive,
        }
    }

    fn check_database(database: &[Clause], candidates: &[Clause]) {
        let stream = 17;
        let mut checker = LratChecker::new(stream);
        for (index, clause) in database.iter().enumerate() {
            let packed = checker
                .prepare_clauses(std::slice::from_ref(clause))
                .unwrap();
            checker.register_step(
                StepId::new(u32::try_from(index).unwrap()),
                packed,
                ClauseValidity::Scope(ScopeId::FULL),
            );
        }
        let current = StepId::new(u32::try_from(database.len()).unwrap());
        for candidate in candidates {
            let Some(order) = schedule_rup(database, candidate) else {
                continue;
            };
            let hints = order
                .iter()
                .map(|&index| {
                    AcceptedClauseId::new(
                        AcceptedStepId::new(stream, StepId::new(u32::try_from(index).unwrap())),
                        0,
                    )
                })
                .collect::<Vec<_>>();
            checker.check_rup(current, candidate, &hints).unwrap();
            assert!(entailed(database, candidate));

            let mut mutated = hints;
            mutated.last_mut().unwrap().index = u32::MAX;
            assert_eq!(
                checker.check_rup(current, candidate, &mutated).map(drop),
                Err(CertificateError::RupHintMissing)
            );
        }
    }

    fn canonical_clauses() -> Vec<Clause> {
        let mut clauses = Vec::new();
        for mut code in 0..3usize.pow(u32::try_from(VARIABLES).unwrap()) {
            let mut clause = Vec::new();
            for atom in 0..VARIABLES {
                let polarity = code % 3;
                code /= 3;
                if polarity != 0 {
                    clause.push(Literal {
                        atom: AtomRef::Fresh(FreshAtomId::new(u32::try_from(atom).unwrap())),
                        positive: polarity == 1,
                    });
                }
            }
            clauses.push(clause.into_boxed_slice());
        }
        clauses
    }

    fn visit_databases(
        clauses: &[Clause],
        remaining: usize,
        start: usize,
        chosen: &mut Vec<Clause>,
        visit: &mut impl FnMut(&[Clause]),
    ) {
        if remaining == 0 {
            visit(chosen);
            return;
        }
        for index in start..=clauses.len() - remaining {
            chosen.push(clauses[index].clone());
            visit_databases(clauses, remaining - 1, index + 1, chosen, visit);
            chosen.pop();
        }
    }

    fn schedule_rup(database: &[Clause], candidate: &Clause) -> Option<Vec<usize>> {
        let mut assignments = [None; VARIABLES];
        for literal in candidate.iter() {
            assignments[atom_index(*literal)] = Some(!literal.positive);
        }
        let mut used = vec![false; database.len()];
        let mut order = Vec::new();
        loop {
            let mut progress = false;
            for (index, clause) in database.iter().enumerate() {
                if used[index] {
                    continue;
                }
                match raw_clause_value(clause, &assignments) {
                    RawClauseValue::Satisfied | RawClauseValue::NonUnit => {}
                    RawClauseValue::Falsified => {
                        order.push(index);
                        return Some(order);
                    }
                    RawClauseValue::Unit(literal) => {
                        used[index] = true;
                        order.push(index);
                        assignments[atom_index(literal)] = Some(literal.positive);
                        progress = true;
                        break;
                    }
                }
            }
            if !progress {
                return None;
            }
        }
    }

    fn entailed(database: &[Clause], candidate: &Clause) -> bool {
        (0..1usize << VARIABLES).all(|assignment| {
            !database
                .iter()
                .all(|clause| raw_clause_satisfied(clause, assignment))
                || raw_clause_satisfied(candidate, assignment)
        })
    }

    fn raw_clause_satisfied(clause: &Clause, assignment: usize) -> bool {
        clause.iter().any(|literal| {
            let value = assignment & (1 << atom_index(*literal)) != 0;
            value == literal.positive
        })
    }

    enum RawClauseValue {
        Satisfied,
        Falsified,
        Unit(Literal),
        NonUnit,
    }

    fn raw_clause_value(
        clause: &Clause,
        assignments: &[Option<bool>; VARIABLES],
    ) -> RawClauseValue {
        let mut unit = None;
        for &literal in clause.iter() {
            match assignments[atom_index(literal)] {
                Some(value) if value == literal.positive => return RawClauseValue::Satisfied,
                Some(_) => {}
                None if unit.is_some() => return RawClauseValue::NonUnit,
                None => unit = Some(literal),
            }
        }
        unit.map_or(RawClauseValue::Falsified, RawClauseValue::Unit)
    }

    fn atom_index(literal: Literal) -> usize {
        let AtomRef::Fresh(atom) = literal.atom else {
            unreachable!("bounded fixture uses fresh atoms")
        };
        usize::try_from(atom.index()).unwrap()
    }
}
