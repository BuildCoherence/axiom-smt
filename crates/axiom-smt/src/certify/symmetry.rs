use super::hash::{IdHashMap as HashMap, IdHashSet as HashSet};
#[path = "symmetry_operands.rs"]
mod symmetry_operands;
#[path = "symmetry_stamps.rs"]
mod symmetry_stamps;

use crate::term::{Operator, Sort};

use super::schema::{
    AtomRef, CertificateError, CheckBinding, Clause, Literal, QfUfOrbitBlockId,
    QfUfOrbitRestrictionV1, TermRef,
};

#[derive(Clone)]
pub(super) struct OrbitTerm<I> {
    pub(super) operator: Operator,
    pub(super) sort: Sort,
    pub(super) arguments: I,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum QfUfOrbitCanonicalTermV1 {
    Bool(bool),
    Apply(usize, Vec<usize>),
    Equal(Vec<usize>),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    Distinct(Vec<usize>),
}

#[derive(Clone)]
struct ActiveOrbitBlock {
    id: QfUfOrbitBlockId,
    members: Box<[TermRef]>,
    locked: Vec<TermRef>,
    next_position: u32,
}

pub(super) struct QfUfOrbitTransitionV1 {
    active: ActiveOrbitBlock,
    starts_block: bool,
    clause: Clause,
}

#[derive(Default)]
pub(super) struct QfUfOrbitStateV1 {
    next_block: u32,
    active: Option<ActiveOrbitBlock>,
    retired_orbits: Vec<Box<[TermRef]>>,
    clauses: Vec<Clause>,
    recheck_context: bool,
}

impl QfUfOrbitStateV1 {
    pub(super) fn check<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
        &self,
        binding: &CheckBinding,
        restriction: &QfUfOrbitRestrictionV1,
        range: TermRef,
        bool_sort: Sort,
        term: impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    ) -> Result<QfUfOrbitTransitionV1, CertificateError> {
        if !restriction.binding.same_check(binding) {
            return Err(CertificateError::BindingMismatch);
        }
        // The canonical form folds a constant or connective as a truth value and takes the
        // sort of the first one it meets for the Boolean sort, so each must carry the query's.
        let term = |reference| {
            term(reference).filter(|data| {
                matches!(data.operator, Operator::Apply(_) | Operator::Ite)
                    || data.sort == bool_sort
            })
        };
        let members = &restriction.permutation.members;
        let orbit_sort = validate_orbit(members, bool_sort, &term)?;
        validate_full_generators(restriction)?;

        let (starts_block, mut next) = match &self.active {
            Some(active) if restriction.block == active.id => {
                if restriction.position != active.next_position || members != &active.members {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                (false, active.clone())
            }
            _ if restriction.block.index() == self.next_block => {
                if restriction.position != 0 || self.orbit_seen(members) {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                (
                    true,
                    ActiveOrbitBlock {
                        id: restriction.block,
                        members: members.clone(),
                        locked: Vec::new(),
                        next_position: 0,
                    },
                )
            }
            _ => return Err(CertificateError::InvalidSymmetryWitness),
        };

        let candidate =
            term(restriction.candidate).ok_or(CertificateError::InvalidSymmetryWitness)?;
        if candidate.sort != orbit_sort {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        validate_range(range, restriction.candidate, members, &term)?;

        if starts_block {
            self.check_invariance(
                binding,
                members,
                &[
                    &restriction.permutation.transposition,
                    &restriction.permutation.cycle,
                ],
                &term,
            )?;
        }

        for member in orbit_support(restriction.candidate, members, &term)? {
            insert_in_orbit_order(&mut next.locked, member, members);
        }
        if next.locked.contains(&restriction.fresh) || !members.contains(&restriction.fresh) {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        let residual = members
            .iter()
            .copied()
            .filter(|member| !next.locked.contains(member))
            .collect::<Vec<_>>();
        if residual.len() < 2 {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        let (transposition, cycle) = residual_generators(members, &residual);
        if self.recheck_context && !starts_block {
            self.check_invariance(binding, members, &[&transposition, &cycle], &term)?;
        }
        check_term_invariant(
            restriction.candidate,
            members,
            &[&transposition, &cycle],
            &term,
        )?;

        insert_in_orbit_order(&mut next.locked, restriction.fresh, members);
        next.locked = restriction_clause_members(
            &restriction.clause,
            restriction.candidate,
            members,
            &next.locked,
            &term,
        )
        .filter(|bound| bound.len() < members.len())
        .ok_or(CertificateError::InvalidSymmetryWitness)?;
        next.next_position = next
            .next_position
            .checked_add(1)
            .ok_or(CertificateError::InvalidSymmetryWitness)?;
        Ok(QfUfOrbitTransitionV1 {
            active: next,
            starts_block,
            clause: restriction.clause.clone(),
        })
    }

    pub(super) fn invalidate_terms(&mut self) {
        self.recheck_context = true;
    }

    pub(super) fn commit(&mut self, transition: QfUfOrbitTransitionV1) {
        self.recheck_context = false;
        if transition.starts_block {
            if let Some(active) = self.active.take() {
                self.retired_orbits.push(active.members);
            }
            self.next_block = self
                .next_block
                .checked_add(1)
                .expect("checked QF_UF orbit block identity");
        }
        self.active = Some(transition.active);
        self.clauses.push(transition.clause);
    }

    fn orbit_seen(&self, members: &[TermRef]) -> bool {
        self.active
            .iter()
            .map(|active| active.members.as_ref())
            .chain(self.retired_orbits.iter().map(AsRef::as_ref))
            .any(|seen| same_set(seen, members))
    }

    fn check_invariance<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
        &self,
        binding: &CheckBinding,
        members: &[TermRef],
        images: &[&[TermRef]],
        term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    ) -> Result<(), CertificateError> {
        let assertions = binding
            .assertion_terms()
            .map(TermRef::Original)
            .collect::<Vec<_>>();
        let assumptions = binding
            .assumptions()
            .iter()
            .map(|assumption| TermRef::Original(assumption.term))
            .collect::<Vec<_>>();
        check_tagged_invariance(
            &assertions,
            &assumptions,
            &self.clauses,
            members,
            images,
            term,
        )
    }
}

fn check_tagged_invariance<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    assertions: &[TermRef],
    assumptions: &[TermRef],
    clauses: &[Clause],
    members: &[TermRef],
    images: &[&[TermRef]],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Result<(), CertificateError> {
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut original = QfUfOrbitDenseMemoV1::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    let original_assertions = canonical_term_set(
        assertions,
        members,
        members,
        term,
        &mut arena,
        &mut original,
        &mut scratch,
    )?;
    let original_assumptions = canonical_term_set(
        assumptions,
        members,
        members,
        term,
        &mut arena,
        &mut original,
        &mut scratch,
    )?;
    let original_clauses = canonical_clause_multiset(
        clauses,
        members,
        members,
        term,
        &mut arena,
        &mut original,
        &mut scratch,
    )?;
    let mut permuted = QfUfOrbitDenseMemoV1::default();
    for (index, &image) in images.iter().enumerate() {
        if images[..index].contains(&image) {
            continue;
        }
        permuted.clear();
        for (roots, expected) in [
            (assertions, &original_assertions),
            (assumptions, &original_assumptions),
        ] {
            if *expected
                != canonical_term_set(
                    roots,
                    members,
                    image,
                    term,
                    &mut arena,
                    &mut permuted,
                    &mut scratch,
                )?
            {
                return Err(CertificateError::InvalidSymmetryWitness);
            }
        }
        if original_clauses
            != canonical_clause_multiset(
                clauses,
                members,
                image,
                term,
                &mut arena,
                &mut permuted,
                &mut scratch,
            )?
        {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
    }
    Ok(())
}

fn validate_orbit<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    members: &[TermRef],
    bool_sort: Sort,
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Result<Sort, CertificateError> {
    let Some((&first, rest)) = members.split_first() else {
        return Err(CertificateError::InvalidSymmetryWitness);
    };
    if members.len() < 2 || rest.contains(&first) {
        return Err(CertificateError::InvalidSymmetryWitness);
    }
    let first_data = term(first).ok_or(CertificateError::InvalidSymmetryWitness)?;
    if !matches!(first, TermRef::Original(_))
        || first_data.sort == bool_sort
        || !matches!(first_data.operator, Operator::Apply(_))
        || first_data.arguments.len() != 0
    {
        return Err(CertificateError::InvalidSymmetryWitness);
    }
    let mut seen = HashSet::with_capacity_and_hasher(members.len(), Default::default());
    for &member in members {
        let data = term(member).ok_or(CertificateError::InvalidSymmetryWitness)?;
        if !matches!(member, TermRef::Original(_))
            || !seen.insert(member)
            || data.sort != first_data.sort
            || !matches!(data.operator, Operator::Apply(_))
            || data.arguments.len() != 0
        {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
    }
    Ok(first_data.sort)
}

fn validate_full_generators(restriction: &QfUfOrbitRestrictionV1) -> Result<(), CertificateError> {
    let members = &restriction.permutation.members;
    let mut transposition = members.to_vec();
    transposition.swap(0, 1);
    let cycle = (0..members.len())
        .map(|position| members[(position + members.len() - 1) % members.len()])
        .collect::<Vec<_>>();
    if restriction.permutation.transposition.as_ref() != transposition
        || restriction.permutation.cycle.as_ref() != cycle
    {
        return Err(CertificateError::InvalidSymmetryWitness);
    }
    Ok(())
}

fn validate_range<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    range: TermRef,
    candidate: TermRef,
    members: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Result<(), CertificateError> {
    // A fresh term can copy a member that no permutation of the orbit moves.
    if !matches!(candidate, TermRef::Original(_)) {
        return Err(CertificateError::InvalidSymmetryWitness);
    }
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    let mut memo = HashMap::default();
    let mut canonical = |root| {
        canonicalize(
            root,
            members,
            members,
            term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
    };
    let candidate = canonical(candidate)?;
    let range = canonical(range).map_err(|_| CertificateError::InvalidSymmetryWitness)?;
    let members = members
        .iter()
        .map(|&member| canonical(member))
        .collect::<Result<Vec<_>, _>>()?;
    let QfUfOrbitCanonicalTermV1::Or(disjuncts) = &arena.nodes[range] else {
        return Err(CertificateError::InvalidSymmetryWitness);
    };
    // A canonical disjunction has two operands or more and no operand twice, so the equalities
    // below name at least two members.
    for &disjunct in disjuncts {
        let QfUfOrbitCanonicalTermV1::Equal(sides) = &arena.nodes[disjunct] else {
            return Err(CertificateError::InvalidSymmetryWitness);
        };
        let member = match sides[..] {
            [left, right] if left == candidate => right,
            [left, right] if right == candidate => left,
            _ => return Err(CertificateError::InvalidSymmetryWitness),
        };
        if !members.contains(&member) {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
    }
    Ok(())
}

/// The members that the canonical form of `root` keeps, in orbit order.
fn orbit_support<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    members: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Result<Vec<TermRef>, CertificateError> {
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    let mut memo = HashMap::default();
    let mut canonical = |root| {
        canonicalize(
            root,
            members,
            members,
            term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
    };
    let root = canonical(root)?;
    let identities = members
        .iter()
        .map(|&member| canonical(member))
        .collect::<Result<Vec<_>, _>>()?;
    let kept = arena.reachable(root);
    Ok(members
        .iter()
        .zip(identities)
        .filter(|(_, identity)| kept.contains(identity))
        .map(|(&member, _)| member)
        .collect())
}

fn residual_generators(members: &[TermRef], residual: &[TermRef]) -> (Vec<TermRef>, Vec<TermRef>) {
    let mut transposition = members.to_vec();
    let left = members
        .iter()
        .position(|member| *member == residual[0])
        .expect("residual member belongs to orbit");
    let right = members
        .iter()
        .position(|member| *member == residual[1])
        .expect("residual member belongs to orbit");
    transposition.swap(left, right);

    let mut cycle = members.to_vec();
    for (position, &member) in residual.iter().enumerate() {
        let index = members
            .iter()
            .position(|candidate| *candidate == member)
            .expect("residual member belongs to orbit");
        cycle[index] = residual[(position + residual.len() - 1) % residual.len()];
    }
    (transposition, cycle)
}

/// The members that `clause` bounds `candidate` to, in orbit order, when every locked member is
/// one of them.
///
/// A member beyond the locked ones only weakens the clause; the caller locks it, so that the
/// permutations of the members left over still fix the clause.
fn restriction_clause_members<
    I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator,
>(
    clause: &Clause,
    candidate: TermRef,
    members: &[TermRef],
    locked: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Option<Vec<TermRef>> {
    let mut bound = Vec::with_capacity(clause.len());
    let mut remaining = members.iter().copied();
    for literal in clause.iter() {
        let Literal {
            atom: AtomRef::Term(equality),
            positive: true,
        } = literal
        else {
            return None;
        };
        let data = term(*equality).filter(|data| data.operator == Operator::Equal)?;
        let member = remaining.find(|&member| data.arguments.clone().eq([candidate, member]))?;
        bound.push(member);
    }
    locked
        .iter()
        .all(|member| bound.contains(member))
        .then_some(bound)
}

fn check_term_invariant<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    candidate: TermRef,
    members: &[TermRef],
    images: &[&[TermRef]],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
) -> Result<(), CertificateError> {
    let mut arena = QfUfOrbitCanonicalArenaV1::default();
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    let mut memo = HashMap::default();
    let original = canonicalize(
        candidate,
        members,
        members,
        term,
        &mut arena,
        &mut memo,
        &mut scratch,
    )?;
    for (index, &image) in images.iter().enumerate() {
        if images[..index].contains(&image) {
            continue;
        }
        memo.clear();
        if original
            != canonicalize(
                candidate,
                members,
                image,
                term,
                &mut arena,
                &mut memo,
                &mut scratch,
            )?
        {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
    }
    Ok(())
}

trait QfUfOrbitMemoV1 {
    fn get(&self, term: &TermRef) -> Option<&usize>;
    fn insert(&mut self, term: TermRef, value: usize) -> Option<usize>;
    fn contains_key(&self, term: &TermRef) -> bool {
        self.get(term).is_some()
    }
    #[cfg(test)]
    fn snapshot(&self) -> HashMap<TermRef, usize>;
}

impl QfUfOrbitMemoV1 for HashMap<TermRef, usize> {
    fn get(&self, term: &TermRef) -> Option<&usize> {
        self.get(term)
    }
    fn insert(&mut self, term: TermRef, value: usize) -> Option<usize> {
        self.insert(term, value)
    }
    #[cfg(test)]
    fn snapshot(&self) -> HashMap<TermRef, usize> {
        self.clone()
    }
}

#[derive(Default)]
struct QfUfOrbitDenseMemoV1 {
    dense: Vec<Option<(u64, usize)>>,
    original_owner: Option<(u64, u64)>,
    dense_count: usize,
    sparse: HashMap<TermRef, usize>,
    #[cfg(test)]
    reference: HashMap<TermRef, usize>,
}

impl QfUfOrbitDenseMemoV1 {
    const INITIAL_SLOTS: usize = 1024;
    const SLOTS_PER_TERM: usize = 8;

    #[inline]
    fn slot(index: u32, fresh: bool) -> Option<usize> {
        (index as usize)
            .checked_mul(2)
            .and_then(|slot| slot.checked_add(usize::from(fresh)))
    }

    fn len(&self) -> usize {
        self.dense_count + self.sparse.len()
    }

    fn clear(&mut self) {
        self.dense.clear();
        self.dense_count = 0;
        self.original_owner = None;
        self.sparse.clear();
        #[cfg(test)]
        self.reference.clear();
    }

    fn insert_current(&mut self, term: TermRef, value: usize) -> Option<usize> {
        let (index, fresh, incarnation) = match term {
            TermRef::Original(original) => {
                let (context, generation, incarnation, index) = original.identity_key();
                if *self.original_owner.get_or_insert((context, generation))
                    != (context, generation)
                {
                    return self.sparse.insert(term, value);
                }
                (index, false, incarnation)
            }
            TermRef::Fresh(term) => (term.index(), true, 0),
        };
        let limit = self
            .len()
            .saturating_mul(Self::SLOTS_PER_TERM)
            .saturating_add(Self::INITIAL_SLOTS);
        if let Some(slot) = Self::slot(index, fresh).filter(|&slot| slot < limit) {
            if self.dense.len() <= slot {
                self.dense.resize(slot + 1, None);
            }
            match &mut self.dense[slot] {
                Some((known, previous)) if *known == incarnation => {
                    return Some(std::mem::replace(previous, value));
                }
                entry @ None => {
                    *entry = Some((incarnation, value));
                    self.dense_count += 1;
                    return self.sparse.remove(&term);
                }
                Some(_) => {}
            }
        }
        self.sparse.insert(term, value)
    }
}

impl QfUfOrbitMemoV1 for QfUfOrbitDenseMemoV1 {
    #[inline]
    fn get(&self, term: &TermRef) -> Option<&usize> {
        let location = match *term {
            TermRef::Original(original) => {
                let (context, generation, incarnation, index) = original.identity_key();
                (self.original_owner == Some((context, generation)))
                    .then(|| Self::slot(index, false).map(|slot| (slot, incarnation)))
                    .flatten()
            }
            TermRef::Fresh(term) => Self::slot(term.index(), true).map(|slot| (slot, 0)),
        };
        let result = location
            .and_then(|(slot, incarnation)| {
                self.dense
                    .get(slot)
                    .and_then(Option::as_ref)
                    .filter(|(known, _)| *known == incarnation)
            })
            .map(|(_, value)| value)
            .or_else(|| self.sparse.get(term));
        #[cfg(test)]
        assert_eq!(result, self.reference.get(term));
        result
    }

    fn insert(&mut self, term: TermRef, value: usize) -> Option<usize> {
        #[cfg(test)]
        let expected = self.reference.insert(term, value);
        let result = self.insert_current(term, value);
        #[cfg(test)]
        {
            assert_eq!(result, expected);
            assert_eq!(self.len(), self.reference.len());
        }
        result
    }

    #[cfg(test)]
    fn snapshot(&self) -> HashMap<TermRef, usize> {
        let mut snapshot = self.sparse.clone();
        for (slot, entry) in self.dense.iter().enumerate() {
            let Some(&(incarnation, value)) = entry.as_ref() else {
                continue;
            };
            let index = u32::try_from(slot / 2).expect("dense slot comes from a term index");
            let term = if slot % 2 == 0 {
                let (context, generation) =
                    self.original_owner.expect("original slot has an owner");
                TermRef::Original(crate::term::Term::from_identity_key((
                    context,
                    generation,
                    incarnation,
                    index,
                )))
            } else {
                TermRef::Fresh(super::schema::FreshTermId::new(index))
            };
            snapshot.insert(term, value);
        }
        assert_eq!(snapshot, self.reference);
        snapshot
    }
}

fn canonical_term_set<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    terms: &[TermRef],
    members: &[TermRef],
    images: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    arena: &mut QfUfOrbitCanonicalArenaV1,
    memo: &mut impl QfUfOrbitMemoV1,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<HashSet<usize>, CertificateError> {
    let mut canonical = HashSet::default();
    for &root in terms {
        let root = canonicalize(root, members, images, term, arena, memo, scratch)?;
        arena.insert_conjuncts(root, &mut canonical);
    }
    if let Some(false_id) = canonical
        .iter()
        .copied()
        .find(|&id| arena.nodes[id] == QfUfOrbitCanonicalTermV1::Bool(false))
    {
        canonical.clear();
        canonical.insert(false_id);
    }
    Ok(canonical)
}

fn canonical_clause_multiset<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    clauses: &[Clause],
    members: &[TermRef],
    images: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    arena: &mut QfUfOrbitCanonicalArenaV1,
    memo: &mut impl QfUfOrbitMemoV1,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<HashMap<usize, usize>, CertificateError> {
    let mut multiset = HashMap::default();
    for clause in clauses {
        let mut disjuncts = Vec::with_capacity(clause.len());
        for literal in clause {
            let AtomRef::Term(atom) = literal.atom else {
                return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1);
            };
            let atom = canonicalize(atom, members, images, term, arena, memo, scratch)?;
            disjuncts.push(if literal.positive {
                atom
            } else {
                arena.negation(atom)
            });
        }
        let clause = arena.associative(QfUfOrbitCanonicalOperatorV1::Or, disjuncts)?;
        *multiset.entry(clause).or_default() += 1;
    }
    Ok(multiset)
}

#[derive(Clone, Copy)]
enum QfUfOrbitCanonicalOperatorV1 {
    And,
    Or,
}

// The certifier may not import the engine; gate and counter live here under the
// shared test-recompute switch.
#[cfg(test)]
pub(super) mod reference_gate {
    use std::cell::Cell;
    use std::sync::OnceLock;

    const SKIP: &str = "AXIOM_SMT_SKIP_TEST_RECOMPUTES";

    static ENV_SKIP: OnceLock<bool> = OnceLock::new();

    thread_local! {
        static OVERRIDE: Cell<Option<bool>> = const { Cell::new(None) };
        static SKIPPED: Cell<u64> = const { Cell::new(0) };
        static RUN: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) struct Override(Option<bool>);

    impl Drop for Override {
        fn drop(&mut self) {
            OVERRIDE.with(|current| current.set(self.0));
        }
    }

    /// Thread-local override of the environment switch, until the guard drops.
    pub(super) fn set_off_for_test(off: bool) -> Override {
        Override(OVERRIDE.with(|current| current.replace(Some(off))))
    }

    fn off() -> bool {
        match OVERRIDE.with(|current| current.get()) {
            Some(off) => off,
            None => *ENV_SKIP.get_or_init(|| std::env::var_os(SKIP).is_some()),
        }
    }

    /// Whether the symmetry canonical reference runs now, asked once per
    /// `canonicalize` call; counts the asks skipped under the switch.
    pub(super) fn gate() -> bool {
        let run = !off();
        if !run {
            SKIPPED.with(|count| count.set(count.get() + 1));
        }
        run
    }

    /// Records that the reference ran, called at the call site inside the
    /// gated branch (where the reference's canonicalize is called), not
    /// inside gate().
    pub(super) fn note_run() {
        RUN.with(|count| count.set(count.get() + 1));
    }

    /// Symmetry canonical reference asks skipped on this thread.
    pub(crate) fn skipped() -> u64 {
        SKIPPED.with(|count| count.get())
    }

    /// Symmetry canonical references actually run on this thread.
    pub(crate) fn run() -> u64 {
        RUN.with(|count| count.get())
    }
}

/// The reference gate's comparison: the current run must match the reference's
/// result, arena, and memo.
#[cfg(test)]
fn symmetry_canonical_matches(
    result: usize,
    expected: usize,
    arena: &QfUfOrbitCanonicalArenaV1,
    previous_arena: &QfUfOrbitCanonicalArenaV1,
    memo: &HashMap<TermRef, usize>,
    previous_memo: &HashMap<TermRef, usize>,
) {
    assert_eq!(result, expected);
    assert_eq!(arena.nodes, previous_arena.nodes);
    assert_eq!(arena.sorts, previous_arena.sorts);
    assert_eq!(arena.boolean_sort, previous_arena.boolean_sort);
    assert_eq!(arena.orbit, previous_arena.orbit);
    assert_eq!(*memo, *previous_memo);
}
fn canonicalize<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    members: &[TermRef],
    images: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    arena: &mut QfUfOrbitCanonicalArenaV1,
    memo: &mut impl QfUfOrbitMemoV1,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<usize, CertificateError> {
    #[cfg(test)]
    if symmetry_memo_tests::using_previous() {
        let mut previous_memo = memo.snapshot();
        let result = symmetry_canonical_reference::canonicalize(
            root,
            members,
            images,
            term,
            arena,
            &mut previous_memo,
            &mut symmetry_canonical_reference::QfUfOrbitCanonicalScratchV1::default(),
        );
        for (term, id) in previous_memo {
            memo.insert(term, id);
        }
        return result;
    }
    #[cfg(test)]
    if reference_gate::gate() {
        let mut previous_arena = arena.clone();
        let mut previous_memo = memo.snapshot();
        reference_gate::note_run();
        let expected = symmetry_canonical_reference::canonicalize(
            root,
            members,
            images,
            term,
            &mut previous_arena,
            &mut previous_memo,
            &mut symmetry_canonical_reference::QfUfOrbitCanonicalScratchV1::default(),
        );
        let result = canonicalize_current(root, members, images, term, arena, memo, scratch);
        match (&result, &expected) {
            (Ok(result_value), Ok(expected_value)) => symmetry_canonical_matches(
                *result_value,
                *expected_value,
                arena,
                &previous_arena,
                &memo.snapshot(),
                &previous_memo,
            ),
            (Err(_), Err(_)) => {}
            _ => panic!("current and reference canonicalize disagree on success"),
        }
        return result;
    }
    canonicalize_current(root, members, images, term, arena, memo, scratch)
}

fn canonicalize_current<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    members: &[TermRef],
    images: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    arena: &mut QfUfOrbitCanonicalArenaV1,
    memo: &mut impl QfUfOrbitMemoV1,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<usize, CertificateError> {
    if let Some(&id) = memo.get(&root) {
        return Ok(id);
    }
    if arena.orbit.is_none() {
        let mut orbit = HashSet::with_capacity_and_hasher(members.len(), Default::default());
        for data in members.iter().filter_map(|&member| term(member)) {
            if let (Operator::Apply(declaration), 0) = (data.operator, data.arguments.len()) {
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    Vec::new(),
                ));
                orbit.insert(arena.typed(identity, data.sort)?);
            }
        }
        arena.orbit = Some(orbit);
    }
    scratch.pending.clear();
    scratch.frontier_arguments.clear();
    scratch.pending.push((root, None));
    while let Some((current, expanded)) = scratch.pending.pop() {
        if memo.contains_key(&current) {
            continue;
        }
        let (data, frontier) = if let Some(data) = expanded {
            data
        } else {
            if let Some(image) = image_of(current, members, images) {
                let data = term(image).ok_or(CertificateError::InvalidSymmetryWitness)?;
                let Operator::Apply(declaration) = data.operator else {
                    return Err(CertificateError::InvalidSymmetryWitness);
                };
                if data.arguments.len() != 0 {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    Vec::new(),
                ));
                memo.insert(current, arena.typed(identity, data.sort)?);
                continue;
            }
            let data = term(current).ok_or(CertificateError::InvalidSymmetryWitness)?;
            if !matches!(data.operator, Operator::Apply(_) | Operator::Ite)
                && *arena.boolean_sort.get_or_insert(data.sort) != data.sort
            {
                return Err(CertificateError::InvalidSymmetryWitness);
            }
            let frontier = if matches!(data.operator, Operator::And | Operator::Or) {
                Some(associative_leaves(current, data.operator, term, scratch)?)
            } else {
                None
            };
            scratch
                .pending
                .push((current, Some((data.clone(), frontier))));
            let mut push = |argument| {
                if !memo.contains_key(&argument) {
                    scratch.pending.push((argument, None));
                }
            };
            match frontier {
                Some(start) => scratch.frontier_arguments[start..]
                    .iter()
                    .rev()
                    .copied()
                    .for_each(push),
                None => data.arguments.rev().for_each(&mut push),
            }
            continue;
        };
        let resolve = |argument| {
            memo.get(&argument)
                .copied()
                .ok_or(CertificateError::InvalidSymmetryWitness)
        };
        let arguments = match frontier {
            Some(start) => {
                let arguments = symmetry_operands::resolve(
                    scratch.frontier_arguments[start..].iter().copied(),
                    resolve,
                )?;
                scratch.frontier_arguments.truncate(start);
                arguments
            }
            None => symmetry_operands::resolve(data.arguments, resolve)?,
        };
        let well_sorted = match data.operator {
            Operator::Equal | Operator::Distinct => arguments
                .windows(2)
                .all(|pair| arena.sorts[pair[0]] == arena.sorts[pair[1]]),
            Operator::Not | Operator::And | Operator::Or => arguments
                .iter()
                .all(|&argument| arena.sorts[argument] == Some(data.sort)),
            _ => true,
        };
        if !well_sorted {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        let canonical = match data.operator {
            Operator::BitVector(_) => {
                return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
            }
            Operator::BoolConst(value) if arguments.is_empty() => {
                arena.intern(QfUfOrbitCanonicalTermV1::Bool(value))
            }
            Operator::Apply(declaration) => {
                let constant = arguments.is_empty();
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    arguments,
                ));
                // A copy of a member under another term would stay where a permutation moves
                // the member.
                if constant
                    && arena
                        .orbit
                        .as_ref()
                        .is_some_and(|orbit| orbit.contains(&identity))
                {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                identity
            }
            Operator::Equal if arguments.len() == 2 => arena.equality(arguments[0], arguments[1]),
            Operator::Distinct if arguments.len() == 2 => {
                let equality = arena.equality(arguments[0], arguments[1]);
                arena.negation(equality)
            }
            Operator::Distinct if arguments.len() > 2 => {
                // Only two truth values exist, so three Boolean arguments cannot be pairwise
                // distinct.
                let pigeonholed = arena.sorts[arguments[0]] == Some(data.sort);
                let mut arguments = arguments;
                arguments.sort_unstable();
                arena.intern(
                    if pigeonholed || arguments.windows(2).any(|pair| pair[0] == pair[1]) {
                        QfUfOrbitCanonicalTermV1::Bool(false)
                    } else {
                        QfUfOrbitCanonicalTermV1::Distinct(arguments)
                    },
                )
            }
            Operator::Not if arguments.len() == 1 => arena.negation(arguments[0]),
            Operator::And if !arguments.is_empty() => {
                let id = arena.associative(QfUfOrbitCanonicalOperatorV1::And, arguments)?;
                memo.insert(current, arena.typed(id, data.sort)?);
                continue;
            }
            Operator::Or if !arguments.is_empty() => {
                let id = arena.associative(QfUfOrbitCanonicalOperatorV1::Or, arguments)?;
                memo.insert(current, arena.typed(id, data.sort)?);
                continue;
            }
            Operator::BoolConst(_)
            | Operator::Equal
            | Operator::Distinct
            | Operator::Not
            | Operator::And
            | Operator::Or
            | Operator::Implies
            | Operator::Xor
            | Operator::Ite => return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1),
        };
        memo.insert(current, arena.typed(canonical, data.sort)?);
    }
    memo.get(&root)
        .copied()
        .ok_or(CertificateError::InvalidSymmetryWitness)
}

fn associative_leaves<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    operator: Operator,
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<usize, CertificateError> {
    let start = scratch.frontier_arguments.len();
    if let Some(arguments) = scratch.frontiers.get(&(root, operator)) {
        scratch.frontier_arguments.extend_from_slice(arguments);
        return Ok(start);
    }
    scratch.frontier_generation = scratch.frontier_generation.wrapping_add(1);
    if scratch.frontier_generation == 0 {
        scratch.frontier_seen.clear();
        scratch.frontiers.clear();
        scratch.frontier_leaf_count = 0;
        scratch.frontier_generation = 1;
    }
    let seen = &mut scratch.frontier_seen;
    let pending = &mut scratch.frontier_pending;
    pending.clear();
    pending.push(root);
    while let Some(current) = pending.pop() {
        if seen.insert(current, scratch.frontier_generation) == Some(scratch.frontier_generation) {
            continue;
        }
        let data = term(current).ok_or(CertificateError::InvalidSymmetryWitness)?;
        if data.operator == operator {
            if data.arguments.len() < 2 {
                return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1);
            }
            pending.extend(data.arguments);
        } else {
            scratch.frontier_arguments.push(current);
        }
    }
    let arguments = &scratch.frontier_arguments[start..];
    // Bound retained leaves by the source graph, even when normalization collapses long prefixes.
    if arguments.len() <= seen.len().saturating_sub(scratch.frontier_leaf_count) {
        scratch.frontier_leaf_count += arguments.len();
        scratch
            .frontiers
            .insert((root, operator), arguments.to_vec());
    }
    Ok(start)
}

type QfUfOrbitCanonicalPendingV1<I> = (TermRef, Option<(OrbitTerm<I>, Option<usize>)>);

struct QfUfOrbitCanonicalScratchV1<I> {
    pending: Vec<QfUfOrbitCanonicalPendingV1<I>>,
    frontier_arguments: Vec<TermRef>,
    frontiers: HashMap<(TermRef, Operator), Vec<TermRef>>,
    frontier_pending: Vec<TermRef>,
    frontier_seen: symmetry_stamps::TermStamps,
    frontier_generation: usize,
    frontier_leaf_count: usize,
}

impl<I> Default for QfUfOrbitCanonicalScratchV1<I> {
    fn default() -> Self {
        Self {
            pending: Vec::new(),
            frontier_arguments: Vec::new(),
            frontiers: HashMap::default(),
            frontier_pending: Vec::new(),
            frontier_seen: symmetry_stamps::TermStamps::default(),
            frontier_generation: 0,
            frontier_leaf_count: 0,
        }
    }
}

#[derive(Default)]
#[cfg_attr(test, derive(Clone))]
struct QfUfOrbitCanonicalArenaV1 {
    nodes: Vec<QfUfOrbitCanonicalTermV1>,
    ids: HashMap<QfUfOrbitCanonicalTermV1, usize>,
    /// The sort of each node; a constant or connective takes [`Self::boolean_sort`].
    sorts: Vec<Option<Sort>>,
    /// The sort of every constant and connective canonicalized so far.
    boolean_sort: Option<Sort>,
    /// The nodes of the orbit members.
    orbit: Option<HashSet<usize>>,
    pending: Vec<usize>,
}

impl QfUfOrbitCanonicalArenaV1 {
    fn intern(&mut self, node: QfUfOrbitCanonicalTermV1) -> usize {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.sorts.push(match node {
            QfUfOrbitCanonicalTermV1::Apply(..) => None,
            _ => self.boolean_sort,
        });
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        id
    }

    /// Records that a term of `sort` has the canonical form `id`.
    fn typed(&mut self, id: usize, sort: Sort) -> Result<usize, CertificateError> {
        if self.sorts[id]
            .replace(sort)
            .is_some_and(|known| known != sort)
        {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        Ok(id)
    }

    fn negation(&mut self, argument: usize) -> usize {
        match self.nodes[argument] {
            QfUfOrbitCanonicalTermV1::Bool(value) => {
                self.intern(QfUfOrbitCanonicalTermV1::Bool(!value))
            }
            QfUfOrbitCanonicalTermV1::Not(inner) => inner,
            _ => self.intern(QfUfOrbitCanonicalTermV1::Not(argument)),
        }
    }

    fn unnegated(&self, argument: usize) -> (usize, bool) {
        match self.nodes[argument] {
            QfUfOrbitCanonicalTermV1::Not(inner) => (inner, true),
            _ => (argument, false),
        }
    }

    fn constant(&self, argument: usize) -> Option<bool> {
        match self.nodes[argument] {
            QfUfOrbitCanonicalTermV1::Bool(value) => Some(value),
            _ => None,
        }
    }

    /// A negation or a constant is Boolean, so an equality that has one is an equivalence.
    fn equality(&mut self, left: usize, right: usize) -> usize {
        let (left, left_negated) = self.unnegated(left);
        let (right, right_negated) = self.unnegated(right);
        let equality = match (self.constant(left), self.constant(right)) {
            _ if left == right => self.intern(QfUfOrbitCanonicalTermV1::Bool(true)),
            (Some(true), _) => right,
            (_, Some(true)) => left,
            (Some(false), _) => self.negation(right),
            (_, Some(false)) => self.negation(left),
            (None, None) => self.intern(QfUfOrbitCanonicalTermV1::Equal(vec![
                left.min(right),
                left.max(right),
            ])),
        };
        if left_negated == right_negated {
            equality
        } else {
            self.negation(equality)
        }
    }

    fn associative(
        &mut self,
        operator: QfUfOrbitCanonicalOperatorV1,
        mut arguments: Vec<usize>,
    ) -> Result<usize, CertificateError> {
        if arguments.is_empty() {
            return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1);
        }
        let absorbing = matches!(operator, QfUfOrbitCanonicalOperatorV1::Or);
        if arguments
            .iter()
            .any(|&argument| self.constant(argument) == Some(absorbing))
        {
            return Ok(self.intern(QfUfOrbitCanonicalTermV1::Bool(absorbing)));
        }
        arguments.retain(|&argument| self.constant(argument).is_none());
        arguments.sort_unstable();
        arguments.dedup();
        if arguments.iter().any(|&argument| {
            matches!(
                (operator, &self.nodes[argument]),
                (
                    QfUfOrbitCanonicalOperatorV1::And,
                    QfUfOrbitCanonicalTermV1::And(_)
                ) | (
                    QfUfOrbitCanonicalOperatorV1::Or,
                    QfUfOrbitCanonicalTermV1::Or(_)
                )
            )
        }) {
            let mut flattened = HashSet::default();
            for argument in arguments {
                match (operator, &self.nodes[argument]) {
                    (QfUfOrbitCanonicalOperatorV1::And, QfUfOrbitCanonicalTermV1::And(nested))
                    | (QfUfOrbitCanonicalOperatorV1::Or, QfUfOrbitCanonicalTermV1::Or(nested)) => {
                        flattened.extend(nested.iter().copied());
                    }
                    _ => {
                        flattened.insert(argument);
                    }
                }
            }
            arguments = flattened.into_iter().collect();
            arguments.sort_unstable();
        }
        let complementary = arguments.iter().any(|&argument| {
            matches!(
                self.nodes[argument],
                QfUfOrbitCanonicalTermV1::Not(inner) if arguments.binary_search(&inner).is_ok()
            )
        });
        Ok(match arguments.len() {
            _ if complementary => self.intern(QfUfOrbitCanonicalTermV1::Bool(absorbing)),
            0 => self.intern(QfUfOrbitCanonicalTermV1::Bool(!absorbing)),
            1 => arguments[0],
            _ => self.intern(match operator {
                QfUfOrbitCanonicalOperatorV1::And => QfUfOrbitCanonicalTermV1::And(arguments),
                QfUfOrbitCanonicalOperatorV1::Or => QfUfOrbitCanonicalTermV1::Or(arguments),
            }),
        })
    }

    fn reachable(&self, root: usize) -> HashSet<usize> {
        let mut seen = HashSet::default();
        let mut pending = vec![root];
        while let Some(current) = pending.pop() {
            if !seen.insert(current) {
                continue;
            }
            match &self.nodes[current] {
                QfUfOrbitCanonicalTermV1::Bool(_) => {}
                QfUfOrbitCanonicalTermV1::Not(inner) => pending.push(*inner),
                QfUfOrbitCanonicalTermV1::Apply(_, arguments)
                | QfUfOrbitCanonicalTermV1::Equal(arguments)
                | QfUfOrbitCanonicalTermV1::And(arguments)
                | QfUfOrbitCanonicalTermV1::Or(arguments)
                | QfUfOrbitCanonicalTermV1::Distinct(arguments) => {
                    pending.extend_from_slice(arguments);
                }
            }
        }
        seen
    }

    /// Adds `root` to `conjuncts` as the operands of a conjunction and the negated operands of
    /// a negated disjunction.
    fn insert_conjuncts(&mut self, root: usize, conjuncts: &mut HashSet<usize>) {
        let mut pending = std::mem::take(&mut self.pending);
        pending.push(root);
        while let Some(current) = pending.pop() {
            let disjuncts = match &self.nodes[current] {
                QfUfOrbitCanonicalTermV1::And(arguments) => {
                    pending.extend_from_slice(arguments);
                    continue;
                }
                QfUfOrbitCanonicalTermV1::Not(inner) => match &self.nodes[*inner] {
                    QfUfOrbitCanonicalTermV1::Or(arguments) => arguments.clone(),
                    _ => {
                        conjuncts.insert(current);
                        continue;
                    }
                },
                _ => {
                    conjuncts.insert(current);
                    continue;
                }
            };
            for disjunct in disjuncts {
                let negation = self.negation(disjunct);
                pending.push(negation);
            }
        }
        self.pending = pending;
    }
}

fn image_of(source: TermRef, members: &[TermRef], images: &[TermRef]) -> Option<TermRef> {
    members
        .iter()
        .position(|member| *member == source)
        .map(|index| images[index])
}

fn insert_in_orbit_order(target: &mut Vec<TermRef>, member: TermRef, orbit: &[TermRef]) {
    if target.contains(&member) {
        return;
    }
    let position = orbit
        .iter()
        .position(|candidate| *candidate == member)
        .expect("member belongs to orbit");
    let insertion = target
        .iter()
        .position(|candidate| {
            orbit
                .iter()
                .position(|member| member == candidate)
                .expect("locked member belongs to orbit")
                > position
        })
        .unwrap_or(target.len());
    target.insert(insertion, member);
}

fn same_set(left: &[TermRef], right: &[TermRef]) -> bool {
    left.len() == right.len() && left.iter().all(|member| right.contains(member))
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;

    #[test]
    fn symmetry_identity_tables_use_internal_identity_hashing() {
        use std::hash::BuildHasher;
        let memo = HashMap::<TermRef, usize>::default();
        let arena = QfUfOrbitCanonicalArenaV1::default();
        let scratch = QfUfOrbitCanonicalScratchV1::<u32>::default();
        assert_eq!(memo.hasher().hash_one(0u64), 0);
        assert_eq!(arena.ids.hasher().hash_one(0u64), 0);
        assert_eq!(scratch.frontier_seen.hasher().hash_one(0u64), 0);
    }

    #[test]
    fn qf_uf_orbit_restrictions_preserve_residual_context_and_recheck_new_blocks() {
        use super::super::schema::{AcceptedStepId, FreshTermId, QfUfOrbitPermutationV1, StepId};

        let mut session = Session::new();
        let sort = session.declare_sort("ResidualOrbitU").unwrap();
        let members = ["a", "b", "c", "d", "e"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let f = session.declare("f", &[sort], sort).unwrap();
        let mut candidates = members
            .map(|member| session.apply(f, &[member]).unwrap())
            .to_vec();
        for name in ["x", "y"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            candidates.push(session.apply(declaration, &[]).unwrap());
        }
        let equalities = candidates
            .iter()
            .map(|&candidate| {
                members.map(|member| {
                    session
                        .construct(Operator::Equal, &[candidate, member])
                        .unwrap()
                })
            })
            .collect::<Vec<_>>();
        let mut ranges = Vec::new();
        let mut overlapping_range = None;
        for (candidate, equalities) in equalities.iter().enumerate() {
            let range = session.construct(Operator::Or, equalities).unwrap();
            session.assert(range, None).unwrap();
            ranges.push(range);
            for a in 0..members.len() {
                for b in a + 1..members.len() {
                    for c in b + 1..members.len() {
                        let subset = session
                            .construct(Operator::Or, &[equalities[a], equalities[b], equalities[c]])
                            .unwrap();
                        session.assert(subset, None).unwrap();
                        if candidate == 0 && [a, b, c] == [0, 2, 4] {
                            overlapping_range = Some(subset);
                        }
                    }
                }
            }
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let retired = std::cell::Cell::new(false);
        let fresh_equality = TermRef::Fresh(FreshTermId::new(0));
        let term = |term| {
            let term = match term {
                TermRef::Original(term) => term,
                term if term == fresh_equality && !retired.get() => equalities[0][0],
                _ => return None,
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let members = members.map(TermRef::Original);
        let permutation = QfUfOrbitPermutationV1 {
            members: members.into(),
            transposition: [members[1], members[0], members[2], members[3], members[4]].into(),
            cycle: [members[4], members[0], members[1], members[2], members[3]].into(),
        };
        let mut state = QfUfOrbitStateV1::default();
        for (position, candidate) in [0, 5, 6].into_iter().enumerate() {
            let restriction = QfUfOrbitRestrictionV1 {
                binding: binding.clone(),
                block: QfUfOrbitBlockId::new(0),
                position: position as u32,
                permutation: permutation.clone(),
                range_premise: AcceptedStepId::new(1, StepId::new(0)),
                candidate: TermRef::Original(candidates[candidate]),
                fresh: members[position + 1],
                clause: equalities[candidate][..position + 2]
                    .iter()
                    .map(|&equality| {
                        let term = if equality == equalities[0][0] {
                            fresh_equality
                        } else {
                            TermRef::Original(equality)
                        };
                        Literal::positive(AtomRef::Term(term))
                    })
                    .collect(),
            };
            if position == 1 {
                retired.set(true);
                state.invalidate_terms();
                assert!(matches!(
                    state.check(
                        &binding,
                        &restriction,
                        TermRef::Original(ranges[candidate]),
                        snapshot.bool_sort(),
                        term
                    ),
                    Err(CertificateError::InvalidSymmetryWitness)
                ));
                assert!(state.recheck_context);
                retired.set(false);
            }
            let transition = state
                .check(
                    &binding,
                    &restriction,
                    TermRef::Original(ranges[candidate]),
                    snapshot.bool_sort(),
                    term,
                )
                .unwrap();
            state.commit(transition);
            assert!(!state.recheck_context);
            let locked = &state.active.as_ref().unwrap().locked;
            assert_eq!(locked, &members[..position + 2]);
            let residual = members
                .iter()
                .copied()
                .filter(|member| !locked.contains(member))
                .collect::<Vec<_>>();
            let mut images = members;
            for &left in &residual {
                for &right in &residual {
                    images.copy_from_slice(&members);
                    let a = members.iter().position(|member| *member == left).unwrap();
                    let b = members.iter().position(|member| *member == right).unwrap();
                    images.swap(a, b);
                    state
                        .check_invariance(&binding, &members, &[&images], &term)
                        .unwrap();
                }
            }
            let (swap, cycle) = if residual.len() >= 2 {
                residual_generators(&members, &residual)
            } else {
                (members.to_vec(), members.to_vec())
            };
            state
                .check_invariance(&binding, &members, &[&swap], &term)
                .unwrap();
            state
                .check_invariance(&binding, &members, &[&cycle], &term)
                .unwrap();
        }
        let overlapping = [members[0], members[2], members[4]];
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(1),
            position: 0,
            permutation: QfUfOrbitPermutationV1 {
                members: overlapping.into(),
                transposition: [overlapping[1], overlapping[0], overlapping[2]].into(),
                cycle: [overlapping[2], overlapping[0], overlapping[1]].into(),
            },
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: TermRef::Original(candidates[0]),
            fresh: overlapping[1],
            clause: [equalities[0][0], equalities[0][2]]
                .into_iter()
                .map(|equality| Literal::positive(AtomRef::Term(TermRef::Original(equality))))
                .collect(),
        };
        assert!(matches!(
            state.check(
                &binding,
                &restriction,
                TermRef::Original(overlapping_range.unwrap()),
                snapshot.bool_sort(),
                term
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        ));
    }

    #[test]
    fn qf_uf_orbit_context_rejects_copies_of_members_in_an_accepted_clause() {
        use super::super::schema::{AcceptedStepId, FreshTermId, QfUfOrbitPermutationV1, StepId};

        let mut session = Session::new();
        let sort = session.declare_sort("AliasOrbitU").unwrap();
        let members = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let g = session.declare("g", &[sort], sort).unwrap();
        let candidates = members.map(|member| session.apply(g, &[member]).unwrap());
        let equalities = candidates.map(|candidate| {
            members.map(|member| {
                session
                    .construct(Operator::Equal, &[candidate, member])
                    .unwrap()
            })
        });
        let ranges = equalities.map(|equalities| {
            let range = session.construct(Operator::Or, &equalities).unwrap();
            session.assert(range, None).unwrap();
            range
        });
        let value_sort = session.declare_sort("AliasValueV").unwrap();
        let k_declaration = session.declare("k", &[], value_sort).unwrap();
        let k = session.apply(k_declaration, &[]).unwrap();
        let h = session
            .declare("h", &[session.bool_sort()], value_sort)
            .unwrap();
        let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
        let h_truth = session.apply(h, &[truth]).unwrap();
        let fixed = session.construct(Operator::Equal, &[h_truth, k]).unwrap();
        session.assert(fixed, None).unwrap();
        let f = session
            .declare("f", &[sort, sort], session.bool_sort())
            .unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let [a, b, c] = members.map(TermRef::Original);
        let mut fresh = HashMap::default();
        let mut add = |operator, sort, arguments: Vec<TermRef>| {
            let id = TermRef::Fresh(FreshTermId::new(fresh.len() as u32));
            fresh.insert(
                id,
                OrbitTerm {
                    operator,
                    sort,
                    arguments: arguments.into_iter(),
                },
            );
            id
        };
        let alias_a = add(snapshot.term(members[0]).unwrap().operator, sort, vec![]);
        let alias_b = add(snapshot.term(members[1]).unwrap().operator, sort, vec![]);
        let predicates = [
            [a, a],
            [c, c],
            [b, alias_a],
            [c, alias_a],
            [a, b],
            [b, alias_b],
        ]
        .map(|arguments| add(Operator::Apply(f), snapshot.bool_sort(), arguments.to_vec()));
        let disjunction = add(Operator::Or, snapshot.bool_sort(), predicates.to_vec());
        let prior_candidate = add(Operator::Apply(h), value_sort, vec![disjunction]);
        let prior_equality = add(
            Operator::Equal,
            snapshot.bool_sort(),
            vec![prior_candidate, TermRef::Original(k)],
        );
        let term = |term| match term {
            TermRef::Fresh(_) => fresh.get(&term).cloned(),
            TermRef::Original(term) => snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            }),
        };
        let mut state = QfUfOrbitStateV1::default();
        state.commit(QfUfOrbitTransitionV1 {
            active: ActiveOrbitBlock {
                id: QfUfOrbitBlockId::new(0),
                members: [TermRef::Original(k)].into(),
                locked: vec![TermRef::Original(k)],
                next_position: 1,
            },
            starts_block: true,
            clause: [Literal::positive(AtomRef::Term(prior_equality))].into(),
        });
        let permutation = QfUfOrbitPermutationV1 {
            members: [a, b, c].into(),
            transposition: [b, a, c].into(),
            cycle: [c, a, b].into(),
        };
        for images in [
            &permutation.transposition,
            &permutation.cycle,
            &[a, c, b][..],
        ] {
            assert_eq!(
                state.check_invariance(&binding, &[a, b, c], &[images], &term),
                Err(CertificateError::InvalidSymmetryWitness)
            );
        }
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(1),
            position: 0,
            permutation,
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: TermRef::Original(candidates[0]),
            fresh: b,
            clause: equalities[0][..2]
                .iter()
                .map(|&equality| Literal::positive(AtomRef::Term(TermRef::Original(equality))))
                .collect(),
        };
        assert!(matches!(
            state.check(
                &binding,
                &restriction,
                TermRef::Original(ranges[0]),
                snapshot.bool_sort(),
                term
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        ));
    }

    #[test]
    fn qf_uf_orbit_rejects_context_that_only_swap_preserves() {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};

        let mut session = Session::new();
        let sort = session.declare_sort("SwapOnlyU").unwrap();
        let [a, b, c, x] = ["a", "b", "c", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let equalities =
            [a, b, c].map(|member| session.construct(Operator::Equal, &[x, member]).unwrap());
        let range = session.construct(Operator::Or, &equalities).unwrap();
        session.assert(range, None).unwrap();
        let equal_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        session.assert(equal_ab, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let [a, b, c] = [a, b, c].map(TermRef::Original);
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(0),
            position: 0,
            permutation: QfUfOrbitPermutationV1 {
                members: [a, b, c].into(),
                transposition: [b, a, c].into(),
                cycle: [c, a, b].into(),
            },
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: TermRef::Original(x),
            fresh: a,
            clause: vec![Literal::positive(AtomRef::Term(TermRef::Original(
                equalities[0],
            )))]
            .into(),
        };
        assert!(matches!(
            QfUfOrbitStateV1::default().check(
                &binding,
                &restriction,
                TermRef::Original(range),
                snapshot.bool_sort(),
                term,
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        ));
    }

    #[test]
    fn qf_uf_orbit_rejects_context_that_only_cycle_preserves() {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};

        let mut session = Session::new();
        let sort = session.declare_sort("CycleOnlyU").unwrap();
        let [a, b, c, x] = ["a", "b", "c", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let edge = session
            .declare("edge", &[sort, sort], session.bool_sort())
            .unwrap();
        let equalities =
            [a, b, c].map(|member| session.construct(Operator::Equal, &[x, member]).unwrap());
        let range = session.construct(Operator::Or, &equalities).unwrap();
        session.assert(range, None).unwrap();
        for arguments in [[a, b], [b, c], [c, a]] {
            let rotation = session.apply(edge, &arguments).unwrap();
            session.assert(rotation, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let [a, b, c] = [a, b, c].map(TermRef::Original);
        let members = [a, b, c];
        let cycle = [c, a, b];
        assert_eq!(
            QfUfOrbitStateV1::default().check_invariance(&binding, &members, &[&cycle], &term),
            Ok(())
        );
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(0),
            position: 0,
            permutation: QfUfOrbitPermutationV1 {
                members: members.into(),
                transposition: [b, a, c].into(),
                cycle: cycle.into(),
            },
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: TermRef::Original(x),
            fresh: a,
            clause: vec![Literal::positive(AtomRef::Term(TermRef::Original(
                equalities[0],
            )))]
            .into(),
        };
        assert!(matches!(
            QfUfOrbitStateV1::default().check(
                &binding,
                &restriction,
                TermRef::Original(range),
                snapshot.bool_sort(),
                term,
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        ));
    }

    #[test]
    fn qf_uf_orbit_generator_pair_checks_each_mapping_and_context() {
        let mut session = Session::new();
        let sort = session.declare_sort("GeneratorPairU").unwrap();
        let members = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let distinct = session.construct(Operator::Distinct, &members).unwrap();
        let equal = session.construct(Operator::Equal, &members[..2]).unwrap();
        session.assert(distinct, None).unwrap();
        session.assert(equal, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let [a, b, c] = members.map(TermRef::Original);
        let members = [a, b, c];
        let swap = [b, a, c];
        let cycle = [c, a, b];
        let distinct = TermRef::Original(distinct);
        let equal = TermRef::Original(equal);
        let pair = [&swap[..], &cycle[..]];
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let state = QfUfOrbitStateV1::default();
        assert_eq!(
            state.check_invariance(&binding, &members, &[&swap], &term),
            Ok(())
        );
        assert_eq!(
            state.check_invariance(&binding, &members, &pair, &term),
            Err(CertificateError::InvalidSymmetryWitness)
        );
        assert_eq!(
            check_tagged_invariance(&[distinct; 2], &[], &[], &members, &pair, &term),
            Ok(())
        );
        let clause: Clause = vec![Literal::positive(AtomRef::Term(equal))].into();
        for (assertions, assumptions, clauses) in [
            (vec![equal], vec![], vec![]),
            (vec![distinct], vec![equal], vec![]),
            (vec![distinct], vec![], vec![clause]),
        ] {
            assert_eq!(
                check_tagged_invariance(
                    &assertions,
                    &assumptions,
                    &clauses,
                    &members,
                    &[&swap],
                    &term,
                ),
                Ok(())
            );
            assert_eq!(
                check_tagged_invariance(
                    &assertions,
                    &assumptions,
                    &clauses,
                    &members,
                    &pair,
                    &term,
                ),
                Err(CertificateError::InvalidSymmetryWitness)
            );
        }
        assert_eq!(
            check_term_invariant(equal, &members, &[&swap], &term),
            Ok(())
        );
        assert_eq!(
            check_term_invariant(equal, &members, &pair, &term),
            Err(CertificateError::InvalidSymmetryWitness)
        );
        assert_eq!(
            check_term_invariant(distinct, &members, &pair, &term),
            Ok(())
        );
        assert_eq!(
            check_tagged_invariance(&[distinct], &[], &[], &members, &[&swap, &swap], &term),
            Ok(())
        );
    }

    #[test]
    fn qf_uf_orbit_generator_pair_skips_only_identical_mappings() {
        let mut session = Session::new();
        let sort = session.declare_sort("SharedPrefixU").unwrap();
        let members = ["a", "b", "c", "d"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let equal = session.construct(Operator::Equal, &members[1..3]).unwrap();
        session.assert(equal, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let [a, b, c, d] = members.map(TermRef::Original);
        let members = [a, b, c, d];
        let swap = [a, c, b, d];
        let cycle = [a, d, b, c];
        let equal = TermRef::Original(equal);
        let pair = [&swap[..], &cycle[..]];
        assert_eq!(
            check_tagged_invariance(&[equal], &[], &[], &members, &[&swap], &term),
            Ok(())
        );
        assert_eq!(
            check_tagged_invariance(&[equal], &[], &[], &members, &pair, &term),
            Err(CertificateError::InvalidSymmetryWitness)
        );
        assert_eq!(
            check_term_invariant(equal, &members, &[&swap], &term),
            Ok(())
        );
        assert_eq!(
            check_term_invariant(equal, &members, &pair, &term),
            Err(CertificateError::InvalidSymmetryWitness)
        );
    }

    #[test]
    fn qf_uf_orbit_canonicalization_preserves_shared_dags() {
        let mut session = Session::new();
        let sort = session.declare_sort("SharedOrbitU").unwrap();
        let [a, b] = ["a", "b"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let f = session.declare("f", &[sort, sort], sort).unwrap();
        let mut left = a;
        let mut right = b;
        for _ in 0..64 {
            left = session.apply(f, &[left, left]).unwrap();
            right = session.apply(f, &[right, right]).unwrap();
        }
        let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
        let mut conjunction = equality;
        let mut disjunction = equality;
        for _ in 0..64 {
            conjunction = session
                .construct(Operator::And, &[conjunction, conjunction])
                .unwrap();
            disjunction = session
                .construct(Operator::Or, &[disjunction, disjunction])
                .unwrap();
        }
        session.assert(conjunction, None).unwrap();
        session.assert(disjunction, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |term| {
            let TermRef::Original(term) = term else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let members = [a, b].map(TermRef::Original);
        let images = [b, a].map(TermRef::Original);
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let mut original = HashMap::default();
        let mut permuted = HashMap::default();
        let expected = canonicalize(
            TermRef::Original(equality),
            &members,
            &members,
            &term,
            &mut arena,
            &mut original,
            &mut scratch,
        )
        .unwrap();
        for root in [conjunction, disjunction] {
            assert_eq!(
                canonicalize(
                    TermRef::Original(root),
                    &members,
                    &members,
                    &term,
                    &mut arena,
                    &mut original,
                    &mut scratch
                )
                .unwrap(),
                expected
            );
            assert_eq!(
                canonicalize(
                    TermRef::Original(root),
                    &members,
                    &images,
                    &term,
                    &mut arena,
                    &mut permuted,
                    &mut scratch
                )
                .unwrap(),
                expected
            );
        }
        assert!(arena.nodes.len() <= 131);
        assert_eq!(
            check_tagged_invariance(
                &[TermRef::Original(left)],
                &[],
                &[],
                &members,
                &[&images],
                &term
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        );
        assert_eq!(
            check_tagged_invariance(
                &[TermRef::Original(equality); 2],
                &[],
                &[],
                &members,
                &[&images],
                &term
            ),
            Ok(())
        );
    }

    #[test]
    fn qf_uf_orbit_canonicalization_flattens_only_associative_frontiers() {
        let mut session = Session::new();
        let leaves = (0..1024)
            .map(|i| {
                let declaration = session
                    .declare(format!("p{i}"), &[], session.bool_sort())
                    .unwrap();
                session.apply(declaration, &[]).unwrap()
            })
            .collect::<Vec<_>>();
        let mut conjunction = leaves[0];
        let mut disjunction = leaves[0];
        for &leaf in &leaves[1..] {
            conjunction = session
                .construct(Operator::And, &[conjunction, leaf])
                .unwrap();
            disjunction = session
                .construct(Operator::Or, &[disjunction, leaf])
                .unwrap();
        }
        let flat = session.construct(Operator::And, &leaves).unwrap();
        session.assert(conjunction, None).unwrap();
        session.assert(disjunction, None).unwrap();
        session.assert(flat, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |term| {
            let TermRef::Original(term) = term else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let mut memo = HashMap::default();
        let and = canonicalize(
            TermRef::Original(conjunction),
            &[],
            &[],
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        let or = canonicalize(
            TermRef::Original(disjunction),
            &[],
            &[],
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        assert_ne!(and, or);
        assert_eq!(
            canonicalize(
                TermRef::Original(flat),
                &[],
                &[],
                &term,
                &mut arena,
                &mut memo,
                &mut scratch
            )
            .unwrap(),
            and
        );
        assert_eq!(arena.nodes.len(), leaves.len() + 2);
        assert_eq!(memo.len(), leaves.len() + 3);
    }

    #[test]
    fn qf_uf_orbit_canonical_scratch_releases_collapsed_frontiers() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let depth = 128;
        let mut disjunction = p;
        let mut conjunction = p;
        let mut roots = Vec::new();
        for _ in 0..depth {
            disjunction = session.construct(Operator::Or, &[disjunction, p]).unwrap();
            conjunction = session
                .construct(Operator::And, &[conjunction, disjunction])
                .unwrap();
            session.assert(conjunction, None).unwrap();
            roots.push(conjunction);
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(current) = reference else {
                return None;
            };
            let data = snapshot.term(current)?;
            Some(OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data.arguments.iter().copied().map(TermRef::Original),
            })
        };
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let mut memo = HashMap::default();
        let expected = canonicalize(
            TermRef::Original(p),
            &[],
            &[],
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        for root in roots {
            assert_eq!(
                canonicalize(
                    TermRef::Original(root),
                    &[],
                    &[],
                    &term,
                    &mut arena,
                    &mut memo,
                    &mut scratch
                )
                .unwrap(),
                expected
            );
            assert!(scratch.frontier_arguments.is_empty());
            assert!(scratch.frontier_arguments.capacity() <= 4 * depth);
        }
        assert_eq!(arena.nodes.len(), 1);
    }

    #[test]
    fn qf_uf_orbit_canonical_scratch_checks_nested_forms_and_argument_order() {
        let mut session = Session::new();
        let sort = session.declare_sort("ScratchU").unwrap();
        let [a, b] = ["a", "b"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let f = session.declare("f", &[sort, sort], sort).unwrap();
        let left = session.apply(f, &[a, b]).unwrap();
        let right = session.apply(f, &[b, a]).unwrap();
        let p = session.construct(Operator::Equal, &[left, a]).unwrap();
        let q = session.construct(Operator::Equal, &[right, b]).unwrap();
        let and = session.construct(Operator::And, &[p, q]).unwrap();
        let or = session.construct(Operator::Or, &[p, q]).unwrap();
        let hidden = session.construct(Operator::Or, &[and, and]).unwrap();
        let nested = session.construct(Operator::And, &[hidden, p]).unwrap();
        session.assert(nested, None).unwrap();
        session.assert(or, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mutation = std::cell::Cell::new(0);
        let term = |reference| {
            let TermRef::Original(current) = reference else {
                return None;
            };
            let data = snapshot.term(current)?;
            let mut arguments = data
                .arguments
                .iter()
                .copied()
                .map(TermRef::Original)
                .collect::<Vec<_>>();
            let mut operator = data.operator;
            if current == hidden {
                match mutation.get() {
                    1 => arguments.truncate(1),
                    2 => operator = Operator::Not,
                    3 => arguments[0] = TermRef::Fresh(super::super::schema::FreshTermId::new(0)),
                    _ => {}
                }
            }
            Some(OrbitTerm {
                operator,
                sort: data.sort,
                arguments: arguments.into_iter(),
            })
        };
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let mut memo = HashMap::default();
        let mut canonical = |root| {
            canonicalize(
                TermRef::Original(root),
                &[],
                &[],
                &term,
                &mut arena,
                &mut memo,
                &mut scratch,
            )
            .unwrap()
        };
        assert_eq!(canonical(nested), canonical(and));
        assert_ne!(canonical(and), canonical(or));
        assert_ne!(canonical(left), canonical(right));
        for (value, expected) in [
            (1, CertificateError::UnsupportedQfUfOrbitCanonicalFormV1),
            (2, CertificateError::UnsupportedQfUfOrbitCanonicalFormV1),
            (3, CertificateError::InvalidSymmetryWitness),
        ] {
            mutation.set(value);
            assert_eq!(
                check_term_invariant(TermRef::Original(nested), &[], &[&[]], &term),
                Err(expected)
            );
        }
    }

    #[test]
    fn qf_uf_orbit_v1_never_maps_assertions_to_assumptions() {
        let mut session = Session::new();
        let sort = session.declare_sort("TaggedOrbitU").unwrap();
        let terms = ["a", "b", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let [a, b, x] = terms;
        let equal_xa = session.construct(Operator::Equal, &[x, a]).unwrap();
        let equal_xb = session.construct(Operator::Equal, &[x, b]).unwrap();
        let range = session
            .construct(Operator::Or, &[equal_xa, equal_xb])
            .unwrap();
        session.assert(range, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |term| {
            let TermRef::Original(term) = term else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let members = [a, b].map(TermRef::Original);
        let images = [b, a].map(TermRef::Original);
        assert_eq!(
            check_tagged_invariance(
                &[TermRef::Original(equal_xa)],
                &[TermRef::Original(equal_xb)],
                &[],
                &members,
                &[&images],
                &term,
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        );
    }
    #[test]
    fn orbit_absorption_and_reflexivity_preserve_nonconstant_children() {
        let mut s = Session::new();
        let [p, q] = ["p", "q"].map(|n| {
            let d = s.declare(n, &[], s.bool_sort()).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let truth = s.bool_const(true).unwrap();
        let falsity = s.bool_const(false).unwrap();
        let pp = s.construct(Operator::Equal, &[p, p]).unwrap();
        let pq = s.construct(Operator::Equal, &[p, q]).unwrap();
        let and_false = s.construct(Operator::And, &[p, falsity]).unwrap();
        let and_true = s.construct(Operator::And, &[p, truth]).unwrap();
        let or_true = s.construct(Operator::Or, &[p, truth]).unwrap();
        let or_false = s.construct(Operator::Or, &[p, falsity]).unwrap();
        let nested = s.construct(Operator::Or, &[pq, pp]).unwrap();
        for root in [pp, pq, and_false, and_true, or_true, or_false, nested] {
            s.assert(root, None).unwrap();
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |t| {
            let TermRef::Original(t) = t else {
                return None;
            };
            snapshot.term(t).map(|d| OrbitTerm {
                operator: d.operator,
                sort: d.sort,
                arguments: d.arguments.iter().copied().map(TermRef::Original),
            })
        };
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut memo = HashMap::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let mut ids = Vec::new();
        for root in [
            truth, falsity, p, pq, pp, and_false, and_true, or_true, or_false, nested,
        ] {
            ids.push(
                canonicalize(
                    TermRef::Original(root),
                    &[],
                    &[],
                    &term,
                    &mut arena,
                    &mut memo,
                    &mut scratch,
                )
                .unwrap(),
            );
        }
        assert_eq!(ids[4], ids[0]);
        assert_ne!(ids[3], ids[0]);
        assert_eq!(ids[5], ids[1]);
        assert_ne!(ids[6], ids[1]);
        assert_ne!(ids[6], ids[0]);
        assert_eq!(ids[7], ids[0]);
        assert_ne!(ids[8], ids[0]);
        assert_ne!(ids[8], ids[1]);
        assert_eq!(ids[9], ids[0]);
    }

    #[test]
    fn orbit_range_false_leaves_preserve_equality_members_and_reject_other_leaves() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let [a, b, c, x] = ["a", "b", "c", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let p = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let truth = session.bool_const(true).unwrap();
        let [xa, xb, xc] =
            [a, b, c].map(|member| session.construct(Operator::Equal, &[x, member]).unwrap());
        let inner = session.construct(Operator::Or, &[xa, falsity]).unwrap();
        let nested = session
            .construct(Operator::Or, &[falsity, inner, xb])
            .unwrap();
        let unrelated = session.construct(Operator::Equal, &[a, b]).unwrap();
        let negated = session.construct(Operator::Not, &[xa]).unwrap();
        let cases = [
            (vec![falsity, xa, xb], true),
            (vec![xa, falsity, xb], true),
            (vec![xa, xb, falsity], true),
            (vec![xa, xb, xa], true),
            (vec![xb, xa, xb], true),
            (vec![falsity, xa, xb, xa], true),
            (vec![falsity, falsity], false),
            (vec![xa, falsity], false),
            (vec![xa, falsity, xa], false),
            (vec![xa, xb, truth], false),
            (vec![xa, xb, p], false),
            (vec![xa, xb, xc], false),
            (vec![xa, xb, unrelated], false),
            (vec![xa, xb, negated], false),
        ];
        let mut ranges = Vec::new();
        for (arguments, accepts) in cases {
            let range = session.construct(Operator::Or, &arguments).unwrap();
            ranges.push((range, accepts));
        }
        ranges.push((nested, true));
        for &(range, _) in &ranges {
            session.assert(range, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let candidate = TermRef::Original(x);
        let members = [a, b].map(TermRef::Original);
        for (range, accepts) in ranges {
            assert_eq!(
                validate_range(TermRef::Original(range), candidate, &members, &term),
                if accepts {
                    Ok(())
                } else {
                    Err(CertificateError::InvalidSymmetryWitness)
                },
                "{range:?}",
            );
        }
        for (wrong_sort, arguments) in [(true, vec![]), (false, vec![TermRef::Original(xa)])] {
            let malformed = |reference| {
                let mut data = term(reference)?;
                if reference == TermRef::Original(falsity) {
                    if wrong_sort {
                        data.sort = sort;
                    }
                    data.arguments = arguments.clone().into_iter();
                }
                Some(data)
            };
            assert_eq!(
                validate_range(TermRef::Original(nested), candidate, &members, &malformed),
                Err(CertificateError::InvalidSymmetryWitness),
            );
        }
    }

    #[test]
    fn orbit_distinct_reflexivity_requires_checked_matching_children() {
        use super::super::schema::FreshTermId;

        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let [a, b, c] = ["a", "b", "c"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let f = session.declare("f", &[sort], sort).unwrap();
        let g = session.declare("g", &[sort], sort).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let ga = session.apply(g, &[a]).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let roots = [
            vec![a, a],
            vec![b, b],
            vec![a, b],
            vec![fa, ga],
            vec![a, a, b],
            vec![a, b, c],
            vec![a, b, a],
            vec![a, b, b],
            vec![b, b, b],
        ]
        .map(|arguments| session.construct(Operator::Distinct, &arguments).unwrap());
        for root in roots.into_iter().chain([falsity]) {
            session.assert(root, None).unwrap();
        }
        let cc = session.construct(Operator::Equal, &[c, c]).unwrap();
        session.assert(cc, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        };
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut memo = HashMap::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let ids = roots
            .into_iter()
            .chain([falsity])
            .map(|root| {
                canonicalize(
                    TermRef::Original(root),
                    &[],
                    &[],
                    &term,
                    &mut arena,
                    &mut memo,
                    &mut scratch,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        for index in [0, 1, 4, 6, 7, 8] {
            assert_eq!(ids[index], ids[9]);
        }
        for index in [2, 3, 5] {
            assert_ne!(ids[index], ids[9]);
        }
        let members = [a, b, c].map(TermRef::Original);
        let cycle = [members[2], members[0], members[1]];
        for (root, expected) in [
            (roots[0], Ok(())),
            (roots[2], Err(CertificateError::InvalidSymmetryWitness)),
        ] {
            assert_eq!(
                check_tagged_invariance(
                    &[TermRef::Original(root)],
                    &[],
                    &[],
                    &members,
                    &[&cycle],
                    &term
                ),
                expected
            );
        }
        for arguments in [
            vec![TermRef::Original(a)],
            vec![TermRef::Fresh(FreshTermId::new(u32::MAX)); 2],
            vec![
                TermRef::Original(a),
                TermRef::Original(a),
                TermRef::Fresh(FreshTermId::new(u32::MAX)),
            ],
        ] {
            let malformed = |reference| {
                let mut data = term(reference)?;
                if reference == TermRef::Original(roots[0]) {
                    data.arguments = arguments.clone().into_iter();
                }
                Some(data)
            };
            let mut arena = QfUfOrbitCanonicalArenaV1::default();
            let mut memo = HashMap::default();
            let mut scratch = QfUfOrbitCanonicalScratchV1::default();
            assert!(canonicalize(
                TermRef::Original(roots[0]),
                &[],
                &[],
                &malformed,
                &mut arena,
                &mut memo,
                &mut scratch
            )
            .is_err());
        }
    }

    #[test]
    fn false_root_absorption_preserves_tags_and_clause_multiplicity() {
        let mut s = Session::new();
        let u = s.declare_sort("U").unwrap();
        let [a, b, x] = ["a", "b", "x"].map(|n| {
            let d = s.declare(n, &[], u).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let xa = s.construct(Operator::Equal, &[x, a]).unwrap();
        let xb = s.construct(Operator::Equal, &[x, b]).unwrap();
        let false_root = s.bool_const(false).unwrap();
        let true_root = s.bool_const(true).unwrap();
        let folded = s.construct(Operator::Distinct, &[a, a]).unwrap();
        let p = s.declare("p", &[], s.bool_sort()).unwrap();
        let p = s.apply(p, &[]).unwrap();
        for root in [xa, xb, false_root, true_root, folded, p] {
            s.assert(root, None).unwrap();
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let term = |reference| {
            let TermRef::Original(t) = reference else {
                return None;
            };
            snapshot.term(t).map(|d| OrbitTerm {
                operator: d.operator,
                sort: d.sort,
                arguments: d.arguments.iter().copied().map(TermRef::Original),
            })
        };
        let members = [a, b].map(TermRef::Original);
        let images = [members[1], members[0]];
        let r = TermRef::Original;
        let negative = Err(CertificateError::InvalidSymmetryWitness);
        for (assertions, assumptions, expected) in [
            (vec![r(false_root), r(xa), r(xa)], vec![], Ok(())),
            (vec![r(xa), r(xa), r(false_root)], vec![], Ok(())),
            (vec![r(folded), r(xa)], vec![], Ok(())),
            (vec![], vec![r(false_root), r(xa)], Ok(())),
            (vec![r(false_root), r(xa)], vec![r(xa)], negative),
            (vec![r(xa)], vec![r(false_root), r(xa)], negative),
            (vec![r(true_root), r(xa)], vec![], negative),
            (vec![r(p), r(xa)], vec![], negative),
            (vec![r(xa), r(xa), r(xb)], vec![], Ok(())),
            (vec![], vec![r(xa), r(xa), r(xb)], Ok(())),
            (vec![r(xa), r(xa)], vec![], negative),
            (vec![r(xa), r(xb)], vec![], Ok(())),
            (vec![r(false_root)], vec![r(false_root)], Ok(())),
        ] {
            assert_eq!(
                check_tagged_invariance(
                    &assertions,
                    &assumptions,
                    &[],
                    &members,
                    &[&images],
                    &term
                ),
                expected,
                "{assertions:?} {assumptions:?}"
            );
        }
        let clauses = vec![
            Box::new([]) as Clause,
            vec![Literal::positive(AtomRef::Term(r(xa)))].into_boxed_slice(),
        ];
        assert_eq!(
            check_tagged_invariance(&[r(false_root)], &[], &clauses, &members, &[&images], &term),
            Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
        );
        let clauses = vec![
            vec![Literal::positive(AtomRef::Term(r(false_root)))].into_boxed_slice(),
            vec![Literal::positive(AtomRef::Term(r(xa)))].into_boxed_slice(),
        ];
        assert_eq!(
            check_tagged_invariance(&[r(false_root)], &[], &clauses, &members, &[&images], &term),
            negative
        );
        let asymmetric_duplicate_clauses = vec![
            vec![Literal::positive(AtomRef::Term(r(xa)))].into_boxed_slice(),
            vec![Literal::positive(AtomRef::Term(r(xa)))].into_boxed_slice(),
            vec![Literal::positive(AtomRef::Term(r(xb)))].into_boxed_slice(),
        ];
        assert_eq!(
            check_tagged_invariance(
                &[r(false_root)],
                &[],
                &asymmetric_duplicate_clauses,
                &members,
                &[&images],
                &term
            ),
            negative
        );
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut memo = HashMap::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        let roots = canonical_term_set(
            &[r(xa), r(xa), r(true_root)],
            &members,
            &members,
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(roots.len(), 2);
        assert!(roots.contains(&memo[&r(xa)]));
        let absorbed = canonical_term_set(
            &[r(false_root), r(false_root), r(xa)],
            &members,
            &members,
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(absorbed.len(), 1);
        assert!(absorbed.contains(&memo[&r(false_root)]));
        let false_clause = vec![Literal::positive(AtomRef::Term(r(false_root)))].into_boxed_slice();
        let clauses = vec![
            false_clause.clone(),
            false_clause,
            vec![Literal::positive(AtomRef::Term(r(xa)))].into_boxed_slice(),
        ];
        let retained = canonical_clause_multiset(
            &clauses,
            &members,
            &members,
            &term,
            &mut arena,
            &mut memo,
            &mut scratch,
        )
        .unwrap();
        assert_eq!(retained.len(), 2);
        assert_eq!(retained.get(&memo[&r(false_root)]), Some(&2));
    }

    #[test]
    fn false_root_absorption_validates_every_root_in_each_tag() {
        let mut s = Session::new();
        let u = s.declare_sort("U").unwrap();
        let [a, b] = ["a", "b"].map(|n| {
            let d = s.declare(n, &[], u).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let p = s.declare("p", &[], s.bool_sort()).unwrap();
        let p = s.apply(p, &[]).unwrap();
        let falsity = s.bool_const(false).unwrap();
        let unsupported = s.construct(Operator::Xor, &[p, p]).unwrap();
        for root in [falsity, unsupported] {
            s.assert(root, None).unwrap();
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let retired = std::cell::Cell::new(false);
        let fresh = TermRef::Fresh(super::super::schema::FreshTermId::new(17));
        let term = |reference| {
            let t = match reference {
                TermRef::Original(t) => t,
                t if t == fresh && !retired.get() => p,
                _ => return None,
            };
            snapshot.term(t).map(|d| OrbitTerm {
                operator: d.operator,
                sort: d.sort,
                arguments: d.arguments.iter().copied().map(TermRef::Original),
            })
        };
        let members = [a, b].map(TermRef::Original);
        let images = [members[1], members[0]];
        let f = TermRef::Original(falsity);
        for bad in [
            TermRef::Original(unsupported),
            TermRef::Fresh(super::super::schema::FreshTermId::new(u32::MAX)),
            fresh,
        ] {
            if bad == fresh {
                assert_eq!(
                    check_tagged_invariance(&[f, fresh], &[], &[], &members, &[&images], &term),
                    Ok(())
                );
                retired.set(true);
            }
            let expected = if bad == TermRef::Original(unsupported) {
                CertificateError::UnsupportedQfUfOrbitCanonicalFormV1
            } else {
                CertificateError::InvalidSymmetryWitness
            };
            for roots in [vec![f, bad], vec![bad, f], vec![f, bad, f]] {
                assert_eq!(
                    check_tagged_invariance(&roots, &[], &[], &members, &[&images], &term),
                    Err(expected)
                );
                assert_eq!(
                    check_tagged_invariance(&[], &roots, &[], &members, &[&images], &term),
                    Err(expected)
                );
                let clause = vec![Literal::positive(AtomRef::Term(bad))].into_boxed_slice();
                assert_eq!(
                    check_tagged_invariance(&[f], &[], &[clause], &members, &[&images], &term),
                    Err(expected)
                );
            }
        }
    }

    #[test]
    fn false_context_does_not_relax_orbit_generators_range_or_exact_clause() {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};
        let mut s = Session::new();
        let u = s.declare_sort("U").unwrap();
        let [a, b, c, x, y] = ["a", "b", "c", "x", "y"].map(|n| {
            let d = s.declare(n, &[], u).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let [xa, xb, xc] = [a, b, c].map(|m| s.construct(Operator::Equal, &[x, m]).unwrap());
        let bx = s.construct(Operator::Equal, &[b, x]).unwrap();
        let false_root = s.bool_const(false).unwrap();
        let good = s.construct(Operator::Or, &[xa, xb]).unwrap();
        let bad = s.construct(Operator::Or, &[xa, xc]).unwrap();
        for root in [false_root, good, bad, bx] {
            s.assert(root, None).unwrap();
        }
        let yy = s.construct(Operator::Equal, &[y, y]).unwrap();
        s.assert(yy, None).unwrap();
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let term = |reference| {
            let TermRef::Original(t) = reference else {
                return None;
            };
            snapshot.term(t).map(|d| OrbitTerm {
                operator: d.operator,
                sort: d.sort,
                arguments: d.arguments.iter().copied().map(TermRef::Original),
            })
        };
        let r = TermRef::Original;
        let members = [r(a), r(b)];
        let images = [members[1], members[0]];
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(0),
            position: 0,
            permutation: QfUfOrbitPermutationV1 {
                members: members.into(),
                transposition: images.into(),
                cycle: images.into(),
            },
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: r(x),
            fresh: r(b),
            clause: vec![Literal::positive(AtomRef::Term(r(xb)))].into_boxed_slice(),
        };
        let state = QfUfOrbitStateV1::default();
        assert!(state
            .check(&binding, &restriction, r(good), snapshot.bool_sort(), term)
            .is_ok());
        for attack in 0..7 {
            let mut changed = restriction.clone();
            let mut range = r(good);
            match attack {
                0 => changed.permutation.transposition = members.into(),
                1 => changed.permutation.cycle = [members[0], members[0]].into(),
                2 => range = r(bad),
                3 => changed.candidate = r(y),
                4 => {
                    changed.clause =
                        vec![Literal::positive(AtomRef::Term(r(bx)))].into_boxed_slice()
                }
                5 => changed.clause[0].positive = false,
                6 => {
                    changed.clause = vec![
                        Literal::positive(AtomRef::Term(r(xb))),
                        Literal::positive(AtomRef::Term(r(xa))),
                    ]
                    .into_boxed_slice()
                }
                _ => unreachable!(),
            }
            assert!(
                matches!(
                    state.check(&binding, &changed, range, snapshot.bool_sort(), term),
                    Err(CertificateError::InvalidSymmetryWitness)
                ),
                "attack {attack}"
            );
        }
    }

    const SPELLING_PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const c U)(declare-const x U)(declare-const p Bool)(declare-const q Bool)\
        (declare-fun f (Bool U) U)(declare-fun g (U) U)(declare-fun P (U) Bool)";

    /// Captures the assertions of `script` and returns the constants `names`.
    fn captured<const N: usize>(
        script: &str,
        names: [&str; N],
    ) -> (Session, crate::query::QuerySnapshot, [TermRef; N]) {
        use crate::command::execute;
        use crate::reader::{ReadOutcome, SExprReader};

        let mut session = Session::new();
        let mut reader = SExprReader::new("orbit-spelling.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        let constants = names.map(|name| {
            let declaration = session.lookup_declaration(name).unwrap();
            TermRef::Original(session.apply(declaration, &[]).unwrap())
        });
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        (session, snapshot, constants)
    }

    /// Captures `roots` as assertions over [`SPELLING_PRELUDE`] and returns `a`, `b` and `c`.
    fn spelled(roots: &[&str]) -> (Session, crate::query::QuerySnapshot, [TermRef; 3]) {
        let mut script = String::from(SPELLING_PRELUDE);
        for root in roots {
            script.push_str(&format!("(assert {root})"));
        }
        captured(&script, ["a", "b", "c"])
    }

    fn captured_terms(
        snapshot: &crate::query::QuerySnapshot,
    ) -> impl Fn(TermRef) -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>> + '_ {
        |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            snapshot.term(term).map(|data| OrbitTerm {
                operator: data.operator,
                sort: data.sort,
                arguments: data
                    .arguments
                    .iter()
                    .copied()
                    .map(TermRef::Original)
                    .collect::<Vec<_>>()
                    .into_iter(),
            })
        }
    }

    /// Whether the assertions `roots` are invariant under the transposition of `a` and `b`.
    fn swap_invariance(roots: &[&str]) -> Result<(), CertificateError> {
        let (_session, snapshot, [a, b, _]) = spelled(roots);
        let members = [a, b];
        let assertions = snapshot
            .assertions()
            .iter()
            .map(|assertion| TermRef::Original(assertion.term))
            .collect::<Vec<_>>();
        let term = captured_terms(&snapshot);
        check_tagged_invariance(
            &assertions,
            &[],
            &[],
            &members,
            &[&[members[1], members[0]]],
            &term,
        )
    }

    #[test]
    fn orbit_context_folds_each_engine_normal_form_and_rejects_its_inequivalent_twin() {
        let [fa, fb] = [("a", "b"), ("b", "a")].map(|(member, other)| {
            format!("(or (= (f p {member}) {other}) (= (f p {member}) {member}))")
        });
        let [ga, gb] = [("a", "b"), ("b", "a")].map(|(member, other)| {
            format!("(or (= (g {member}) {other}) (= (g {member}) {member}))")
        });
        let (fa, fb, ga, gb) = (fa.as_str(), fb.as_str(), ga.as_str(), gb.as_str());
        let folded = |spelling: &str| vec![spelling.replace('@', fa), fb.to_string()];
        let accepted: Vec<(&str, Vec<String>)> = vec![
            ("plain", folded("@")),
            ("double negation", folded("(not (not @))")),
            ("fourfold negation", folded("(not (not (not (not @))))")),
            ("false disjunct", folded("(or false @)")),
            ("true conjunct", folded("(and @ true)")),
            ("negated true disjunct", folded("(or @ (not true))")),
            ("negated false conjunct", folded("(and (not false) @)")),
            ("equality with true", folded("(= true @)")),
            ("equality with true, reversed", folded("(= @ true)")),
            ("negation equal to false", folded("(= (not @) false)")),
            (
                "negated negation equal to true",
                folded("(not (= (not @) true))"),
            ),
            ("distinct from false", folded("(distinct false @)")),
            ("not distinct from true", folded("(not (distinct @ true))")),
            ("repeated conjunct", folded("(and @ @)")),
            ("repeated disjunct", folded("(or @ @)")),
            (
                "complementary disjunction as a conjunct",
                folded("(and @ (or q (not q)))"),
            ),
            (
                "complementary conjunction as a disjunct",
                folded("(or (and (not q) q) @)"),
            ),
            (
                "Boolean ternary distinct as a disjunct",
                folded("(or @ (distinct p q (P x)))"),
            ),
            (
                "double negation of a disjunct",
                folded("(or (not (not (= (f p a) b))) (= (f p a) a))"),
            ),
            (
                "double negation under an application",
                folded("(or (= (f (not (not p)) a) b) (= (f p a) a))"),
            ),
            (
                "equality with true under an application",
                folded("(or (= (f (= p true) a) b) (= (f p a) a))"),
            ),
            (
                "reflexive Boolean equality under an application",
                vec![
                    "(or (= (f (= q q) a) b) (= (f true a) a))".to_string(),
                    "(or (= (f true b) a) (= (f true b) b))".to_string(),
                ],
            ),
            (
                "Boolean equality of negations",
                vec![
                    "(= (not (P a)) (not q))".to_string(),
                    "(= q (P b))".to_string(),
                ],
            ),
            (
                "Boolean equality with one negation",
                vec![
                    "(= (not (P a)) q)".to_string(),
                    "(not (= (P b) q))".to_string(),
                ],
            ),
            (
                "Boolean distinct",
                vec![
                    "(distinct (P a) q)".to_string(),
                    "(= (not q) (P b))".to_string(),
                ],
            ),
            (
                "Boolean equality with its own negation",
                vec![format!("(or {fa} (= (P a) (not (P a))))"), fb.to_string()],
            ),
            (
                "conjunction root",
                vec![format!("(and {fa} {ga})"), fb.to_string(), gb.to_string()],
            ),
            (
                "conjunction root with a folded conjunct",
                vec![
                    format!("(and (not (not {fa})) {ga})"),
                    fb.to_string(),
                    gb.to_string(),
                ],
            ),
            (
                "negated disjunction root",
                vec![
                    format!("(not (or (not {fa}) (not {ga})))"),
                    fb.to_string(),
                    gb.to_string(),
                ],
            ),
            (
                "negated disjunction root with a positive disjunct",
                vec![
                    format!("(not (or (not {fa}) (= (g a) x)))"),
                    fb.to_string(),
                    "(not (= (g b) x))".to_string(),
                ],
            ),
            (
                "negated disjunction root over a negated conjunction",
                vec![
                    format!("(not (or (not (and {fa} {ga})) q))"),
                    fb.to_string(),
                    gb.to_string(),
                    "(not q)".to_string(),
                ],
            ),
        ];
        let refused = accepted
            .iter()
            .filter_map(|(name, roots)| {
                let roots = roots.iter().map(String::as_str).collect::<Vec<_>>();
                swap_invariance(&roots).err().map(|error| (name, error))
            })
            .collect::<Vec<_>>();
        assert!(refused.is_empty(), "{refused:?}");
        let rejected: Vec<(&str, Vec<String>)> = vec![
            ("single negation", folded("(not @)")),
            ("triple negation", folded("(not (not (not @)))")),
            ("true disjunct", folded("(or true @)")),
            ("free disjunct", folded("(or q @)")),
            ("equality with false", folded("(= false @)")),
            ("negation equal to true", folded("(= true (not @))")),
            ("distinct from true", folded("(distinct true @)")),
            (
                "not distinct from false",
                folded("(not (distinct false @))"),
            ),
            (
                "consistent conjunction as a disjunct",
                folded("(or (and (not q) p) @)"),
            ),
            (
                "Boolean binary distinct as a disjunct",
                folded("(or @ (distinct p q))"),
            ),
            (
                "uninterpreted ternary distinct as a disjunct",
                folded("(or @ (distinct x a b))"),
            ),
            (
                "negation of a disjunct",
                folded("(or (not (= (f p a) b)) (= (f p a) a))"),
            ),
            (
                "negation under an application",
                folded("(or (= (f (not p) a) b) (= (f p a) a))"),
            ),
            (
                "equality with false under an application",
                folded("(or (= (f (= p false) a) b) (= (f p a) a))"),
            ),
            (
                "Boolean equality with one negation against the unnegated image",
                vec!["(= (not (P a)) q)".to_string(), "(= (P b) q)".to_string()],
            ),
            (
                "Boolean distinct against the equal image",
                vec!["(distinct (P a) q)".to_string(), "(= q (P b))".to_string()],
            ),
            (
                "conjunction root without one image",
                vec![format!("(and {fa} {ga})"), fb.to_string()],
            ),
            (
                "disjunction root",
                vec![format!("(or {fa} {ga})"), fb.to_string(), gb.to_string()],
            ),
            (
                "negated conjunction root",
                vec![
                    format!("(not (and (not {fa}) (not {ga})))"),
                    fb.to_string(),
                    gb.to_string(),
                ],
            ),
            (
                "negated disjunction root with an unnegated image",
                vec![
                    format!("(not (or (not {fa}) (= (g a) x)))"),
                    fb.to_string(),
                    "(= (g b) x)".to_string(),
                ],
            ),
        ];
        for (name, roots) in &rejected {
            let roots = roots.iter().map(String::as_str).collect::<Vec<_>>();
            assert_eq!(
                swap_invariance(&roots),
                Err(CertificateError::InvalidSymmetryWitness),
                "{name}: {roots:?}"
            );
        }
        let (_session, snapshot, [a, b, _]) = spelled(&[&format!("(not (not {fa}))"), fb]);
        let members = [a, b];
        let [folded_root, image] =
            [0, 1].map(|index| TermRef::Original(snapshot.assertions()[index].term));
        assert_eq!(
            check_tagged_invariance(
                &[folded_root],
                &[image],
                &[],
                &members,
                &[&[members[1], members[0]]],
                &captured_terms(&snapshot),
            ),
            Err(CertificateError::InvalidSymmetryWitness)
        );
    }

    /// Validates the root `range` for `candidate` over the orbit `a`, `b`.
    fn spelled_range(candidate: &str, range: &str) -> Result<(), CertificateError> {
        let (_session, snapshot, [a, b, _]) = spelled(&[&format!("(P {candidate})"), range]);
        let [anchor, range] = [0, 1].map(|index| snapshot.assertions()[index].term);
        let candidate = TermRef::Original(snapshot.term(anchor).unwrap().arguments[0]);
        let term = captured_terms(&snapshot);
        validate_range(TermRef::Original(range), candidate, &[a, b], &term)
    }

    #[test]
    fn orbit_range_folds_each_engine_normal_form_and_rejects_its_inequivalent_twin() {
        let accepted = [
            ("plain", "x", "(or (= x a) (= x b))"),
            ("reversed equality", "x", "(or (= a x) (= x b))"),
            (
                "double negation of a leaf",
                "x",
                "(or (= x a) (not (not (= x b))))",
            ),
            ("negated true leaf", "x", "(or (= x a) (= x b) (not true))"),
            (
                "true conjunct of a leaf",
                "x",
                "(or (= x a) (and true (= x b)))",
            ),
            ("leaf equal to true", "x", "(or (= x a) (= true (= x b)))"),
            (
                "repeated conjunct leaf",
                "x",
                "(or (= x a) (and (= x b) (= x b)))",
            ),
            (
                "reflexive distinct leaf",
                "x",
                "(or (= x a) (= x b) (distinct a a))",
            ),
            (
                "absorbed conjunction leaf",
                "x",
                "(or (= x a) (= x b) (and false p))",
            ),
            (
                "complementary conjunction leaf",
                "x",
                "(or (= x a) (= x b) (and q (not q)))",
            ),
            (
                "negated distinct leaf",
                "x",
                "(or (= x a) (not (distinct x b)))",
            ),
            (
                "double negation of a nested range",
                "x",
                "(or false (not (not (or (= x a) (= x b)))))",
            ),
            (
                "double negation of the root",
                "x",
                "(not (not (or (= x a) (= x b))))",
            ),
            (
                "candidate folded in one leaf",
                "(f p x)",
                "(or (= (f (not (not p)) x) a) (= (f p x) b))",
            ),
            (
                "candidate folded at its anchor",
                "(f (= p true) x)",
                "(or (= (f p x) a) (= (f p x) b))",
            ),
        ];
        let refused = accepted
            .iter()
            .filter_map(|&(name, candidate, range)| {
                spelled_range(candidate, range)
                    .err()
                    .map(|error| (name, error))
            })
            .collect::<Vec<_>>();
        assert!(refused.is_empty(), "{refused:?}");
        for (name, candidate, range) in [
            ("negated leaf", "x", "(or (= x a) (not (= x b)))"),
            (
                "triple negation of a leaf",
                "x",
                "(or (= x a) (not (not (not (= x b)))))",
            ),
            ("true leaf", "x", "(or (= x a) (= x b) (not false))"),
            ("free leaf", "x", "(or (= x a) (= x b) (not (not p)))"),
            ("guarded leaf", "x", "(or (= x a) (and q (= x b)))"),
            ("leaf equal to false", "x", "(or (= x a) (= false (= x b)))"),
            ("distinct leaf", "x", "(or (= x a) (distinct x b))"),
            ("one member", "x", "(or (= x a) (and true (= x a)))"),
            (
                "member outside the orbit",
                "x",
                "(or (= x a) (not (not (= x c))))",
            ),
            (
                "leaf over another candidate",
                "x",
                "(or (= x a) (= (g x) b))",
            ),
            (
                "candidate differing under an application",
                "(f p x)",
                "(or (= (f (not p) x) a) (= (f p x) b))",
            ),
            ("conjunction", "x", "(and (= x a) (= x b))"),
            (
                "single negation of the root",
                "x",
                "(not (or (= x a) (= x b)))",
            ),
        ] {
            assert_eq!(
                spelled_range(candidate, range),
                Err(CertificateError::InvalidSymmetryWitness),
                "{name}: {range}"
            );
        }
    }

    /// Checks the first restriction of the orbit `a`, `b`, `c` for `candidate` over its plain
    /// range root; `clause` lists the members of the restriction clause by position.
    fn first_restriction(
        candidate: &str,
        fresh: usize,
        clause: &[usize],
    ) -> Result<(), CertificateError> {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};

        let range = format!("(or (= {candidate} a) (= {candidate} b) (= {candidate} c))");
        let (_session, snapshot, members) = spelled(&[&format!("(P {candidate})"), &range]);
        let [anchor, range] = [0, 1].map(|index| snapshot.assertions()[index].term);
        let mut leaves = Vec::new();
        let mut pending = vec![range];
        while let Some(current) = pending.pop() {
            let data = snapshot.term(current).unwrap();
            if data.operator == Operator::Or {
                pending.extend(data.arguments.iter().rev());
            } else {
                leaves.push(current);
            }
        }
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let restriction = QfUfOrbitRestrictionV1 {
            binding: binding.clone(),
            block: QfUfOrbitBlockId::new(0),
            position: 0,
            permutation: QfUfOrbitPermutationV1 {
                members: members.into(),
                transposition: [members[1], members[0], members[2]].into(),
                cycle: [members[2], members[0], members[1]].into(),
            },
            range_premise: AcceptedStepId::new(1, StepId::new(0)),
            candidate: TermRef::Original(snapshot.term(anchor).unwrap().arguments[0]),
            fresh: members[fresh],
            clause: clause
                .iter()
                .map(|&member| Literal::positive(AtomRef::Term(TermRef::Original(leaves[member]))))
                .collect(),
        };
        let term = captured_terms(&snapshot);
        QfUfOrbitStateV1::default()
            .check(
                &binding,
                &restriction,
                TermRef::Original(range),
                snapshot.bool_sort(),
                &term,
            )
            .map(|_| ())
    }

    #[test]
    fn orbit_candidate_locks_only_the_members_its_canonical_form_keeps() {
        let accepted = [
            ("member-free candidate", "(g x)", 0, &[0][..]),
            ("reflexive equality of a member", "(f (= a a) x)", 0, &[0]),
            (
                "reflexive distinct of a member",
                "(f (distinct b b) x)",
                1,
                &[1],
            ),
            (
                "complementary disjunction over a member",
                "(f (or (P a) (not (P a))) x)",
                0,
                &[0],
            ),
            (
                "absorbed conjunction over a member",
                "(f (and (P c) false) x)",
                2,
                &[2],
            ),
            (
                "Boolean equality of a member atom with its double negation",
                "(f (= (P a) (not (not (P a)))) x)",
                0,
                &[0],
            ),
        ];
        let refused = accepted
            .iter()
            .filter_map(|&(name, candidate, fresh, clause)| {
                first_restriction(candidate, fresh, clause)
                    .err()
                    .map(|error| (name, error))
            })
            .collect::<Vec<_>>();
        assert!(refused.is_empty(), "{refused:?}");
        for (name, candidate, fresh, clause) in [
            (
                "member kept under an application",
                "(f (P a) x)",
                0,
                &[0][..],
            ),
            ("member kept under a negation", "(f (not (P a)) x)", 0, &[0]),
            ("equality of two members", "(f (= a b) x)", 2, &[0, 1, 2]),
            ("clause over another member", "(f (= a a) x)", 0, &[1]),
            ("clause out of orbit order", "(f (= a a) x)", 0, &[1, 0]),
            ("clause that repeats a member", "(f (= a a) x)", 0, &[0, 0]),
            ("clause over every member", "(f (= a a) x)", 0, &[0, 1, 2]),
            ("empty clause", "(f (= a a) x)", 0, &[]),
        ] {
            assert_eq!(
                first_restriction(candidate, fresh, clause),
                Err(CertificateError::InvalidSymmetryWitness),
                "{name}: {candidate}"
            );
        }
        let support = |candidate: &str| {
            let (_session, snapshot, members) =
                spelled(&[&format!("(P {candidate})"), "(distinct a b c)"]);
            let anchor = snapshot.assertions()[0].term;
            let candidate = TermRef::Original(snapshot.term(anchor).unwrap().arguments[0]);
            let term = captured_terms(&snapshot);
            orbit_support(candidate, &members, &term)
                .unwrap()
                .into_iter()
                .map(|member| members.iter().position(|&orbit| orbit == member).unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(support("(g x)"), Vec::<usize>::new());
        assert_eq!(support("(f (= a a) (g c))"), [2]);
        assert_eq!(support("(f (= (g c) (g a)) x)"), [0, 2]);
        assert_eq!(support("(f (or (P b) (not (P b)) (P c)) a)"), [0]);
        assert_eq!(support("(f (and (P b) (not (not (P a)))) c)"), [0, 1, 2]);
    }

    #[test]
    fn orbit_restriction_clause_may_name_more_members_and_locks_each_of_them() {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};

        let (_session, snapshot, members) = captured(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
             (declare-const d U)(declare-const x U)(declare-fun g (U) U)\
             (assert (or (= x a) (= x b) (= x c) (= x d)))\
             (assert (or (= (g x) a) (= (g x) b) (= (g x) c) (= (g x) d)))",
            ["a", "b", "c", "d"],
        );
        let term = captured_terms(&snapshot);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        // The range of each candidate, the candidate, and its equality with each member.
        let ranges = [0, 1].map(|index| {
            let range = TermRef::Original(snapshot.assertions()[index].term);
            let mut leaves = Vec::new();
            let mut pending = vec![range];
            while let Some(current) = pending.pop() {
                let data = term(current).unwrap();
                if data.operator == Operator::Or {
                    pending.extend(data.arguments.rev());
                } else {
                    leaves.push(current);
                }
            }
            let candidate = term(leaves[0]).unwrap().arguments.next().unwrap();
            (range, candidate, leaves)
        });
        let check =
            |state: &QfUfOrbitStateV1, position, range: usize, fresh, clause: &[TermRef]| {
                let (range, candidate, _) = &ranges[range];
                let restriction = QfUfOrbitRestrictionV1 {
                    binding: binding.clone(),
                    block: QfUfOrbitBlockId::new(0),
                    position,
                    permutation: QfUfOrbitPermutationV1 {
                        members: members.into(),
                        transposition: [members[1], members[0], members[2], members[3]].into(),
                        cycle: [members[3], members[0], members[1], members[2]].into(),
                    },
                    range_premise: AcceptedStepId::new(1, StepId::new(0)),
                    candidate: *candidate,
                    fresh,
                    clause: clause
                        .iter()
                        .map(|&equality| Literal::positive(AtomRef::Term(equality)))
                        .collect(),
                };
                state.check(&binding, &restriction, *range, snapshot.bool_sort(), &term)
            };
        let [a, b, c, _] = members;
        let (x, gx) = (&ranges[0].2, &ranges[1].2);
        let invalid = Some(CertificateError::InvalidSymmetryWitness);

        let mut state = QfUfOrbitStateV1::default();
        for (name, fresh, clause) in [
            ("the fresh member is missing", c, &[x[0], x[1]][..]),
            ("an equality of another candidate", b, &[x[0], gx[1]]),
            ("a range is not an equality", b, &[ranges[0].0, x[1]]),
        ] {
            assert_eq!(check(&state, 0, 0, fresh, clause).err(), invalid, "{name}");
        }
        let first = check(&state, 0, 0, b, &[x[0], x[1]]).unwrap();
        assert_eq!(first.active.locked, [a, b]);
        state.commit(first);

        for (name, fresh, clause) in [
            (
                "a member the first clause named is fresh again",
                a,
                &[gx[0], gx[1]][..],
            ),
            (
                "a member the first clause named is left out",
                c,
                &[gx[1], gx[2]],
            ),
            ("every member is named", c, &[gx[0], gx[1], gx[2], gx[3]]),
        ] {
            assert_eq!(check(&state, 1, 1, fresh, clause).err(), invalid, "{name}");
        }
        let second = check(&state, 1, 1, c, &[gx[0], gx[1], gx[2]]).unwrap();
        assert_eq!(second.active.locked, [a, b, c]);
    }

    type FreshTerms = HashMap<TermRef, OrbitTerm<std::vec::IntoIter<TermRef>>>;

    fn fresh_term(
        fresh: &mut FreshTerms,
        operator: Operator,
        sort: Sort,
        arguments: &[TermRef],
    ) -> TermRef {
        let id = TermRef::Fresh(super::super::schema::FreshTermId::new(fresh.len() as u32));
        fresh.insert(
            id,
            OrbitTerm {
                operator,
                sort,
                arguments: Vec::from(arguments).into_iter(),
            },
        );
        id
    }

    /// The captured terms of `snapshot` beside `fresh`.
    fn terms_with<'a>(
        snapshot: &'a crate::query::QuerySnapshot,
        fresh: &'a FreshTerms,
    ) -> impl Fn(TermRef) -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>> + 'a {
        let captured = captured_terms(snapshot);
        move |reference| match reference {
            TermRef::Fresh(_) => fresh.get(&reference).cloned(),
            TermRef::Original(_) => captured(reference),
        }
    }

    #[test]
    fn orbit_checks_reject_a_copy_of_a_member_wherever_it_occurs() {
        let (_session, snapshot, members) =
            spelled(&["(or (= x a) (= x b) (= x c))", "(P a)", "(not p)"]);
        let [a, b, c] = members;
        let [range, p_a] = [0, 1].map(|index| TermRef::Original(snapshot.assertions()[index].term));
        let captured = captured_terms(&snapshot);
        let argument =
            |reference, index| captured(reference).unwrap().arguments.nth(index).unwrap();
        let x = argument(argument(range, 1), 0);
        let operator = |reference| captured(reference).unwrap().operator;
        let sort = |reference| captured(reference).unwrap().sort;
        let boolean = snapshot.bool_sort();

        let mut fresh = FreshTerms::default();
        let copy = fresh_term(&mut fresh, operator(a), sort(a), &[]);
        let p_copy = fresh_term(&mut fresh, operator(p_a), boolean, &[copy]);
        let x_copy = fresh_term(&mut fresh, operator(x), sort(x), &[]);
        let p_x_copy = fresh_term(&mut fresh, operator(p_a), boolean, &[x_copy]);
        let [x_a, x_b, x_c, x_copy_of_a] = [a, b, c, copy]
            .map(|member| fresh_term(&mut fresh, Operator::Equal, boolean, &[x, member]));
        let fresh_range = fresh_term(&mut fresh, Operator::Or, boolean, &[x_a, x_b, x_c]);
        let copied_range = fresh_term(&mut fresh, Operator::Or, boolean, &[x_copy_of_a, x_b, x_c]);
        let term = terms_with(&snapshot, &fresh);
        let swap: &[&[TermRef]] = &[&[b, a, c]];
        let invalid = Err(CertificateError::InvalidSymmetryWitness);

        assert_eq!(
            check_tagged_invariance(&[p_copy], &[], &[], &members, swap, &term),
            invalid
        );
        assert_eq!(
            check_tagged_invariance(&[], &[p_copy], &[], &members, swap, &term),
            invalid
        );
        let clause = [Literal::positive(AtomRef::Term(p_copy))].into();
        assert_eq!(
            check_tagged_invariance(&[], &[], &[clause], &members, swap, &term),
            invalid
        );
        assert_eq!(check_term_invariant(p_copy, &members, swap, &term), invalid);
        assert_eq!(orbit_support(p_copy, &members, &term).map(drop), invalid);
        assert_eq!(validate_range(copied_range, x, &members, &term), invalid);
        assert_eq!(validate_range(range, copy, &members, &term), invalid);
        assert_eq!(validate_range(range, x_copy, &members, &term), invalid);

        // No permutation of the orbit moves `x`, so its copy keeps every check exact.
        assert_eq!(
            check_tagged_invariance(&[p_x_copy], &[], &[], &members, swap, &term),
            Ok(())
        );
        assert_eq!(
            check_term_invariant(p_x_copy, &members, swap, &term),
            Ok(())
        );
        assert_eq!(orbit_support(p_x_copy, &members, &term), Ok(Vec::new()));
        assert_eq!(validate_range(fresh_range, x, &members, &term), Ok(()));
    }

    #[test]
    fn orbit_canonical_forms_reject_ill_sorted_terms() {
        let (_session, snapshot, members) = spelled(&["(not p)", "(P a)", "(distinct a b c)"]);
        let [a, b, _] = members;
        let [not_p, p_a] = [0, 1].map(|index| TermRef::Original(snapshot.assertions()[index].term));
        let captured = captured_terms(&snapshot);
        let p = captured(not_p).unwrap().arguments.next().unwrap();
        let operator = |reference| captured(reference).unwrap().operator;
        let universe = captured(a).unwrap().sort;
        let boolean = snapshot.bool_sort();

        let mut fresh = FreshTerms::default();
        let well_sorted = [
            fresh_term(&mut fresh, Operator::Equal, boolean, &[a, b]),
            fresh_term(&mut fresh, Operator::Equal, boolean, &[p, p_a]),
            fresh_term(&mut fresh, Operator::Distinct, boolean, &[p, p_a, not_p]),
            fresh_term(&mut fresh, Operator::And, boolean, &[p, not_p]),
        ];
        let ill_sorted = [
            fresh_term(&mut fresh, Operator::Equal, boolean, &[a, p]),
            fresh_term(&mut fresh, Operator::Equal, boolean, &[not_p, a]),
            fresh_term(&mut fresh, Operator::Distinct, boolean, &[p, a]),
            fresh_term(&mut fresh, Operator::Distinct, boolean, &[a, b, p]),
            fresh_term(&mut fresh, Operator::Not, boolean, &[a]),
            fresh_term(&mut fresh, Operator::And, boolean, &[p, a]),
            fresh_term(&mut fresh, Operator::Or, boolean, &[a, p]),
            fresh_term(&mut fresh, Operator::Equal, universe, &[a, b]),
            fresh_term(&mut fresh, Operator::And, universe, &[a, a]),
            fresh_term(&mut fresh, Operator::Or, universe, &[b, b]),
            fresh_term(&mut fresh, Operator::Not, universe, &[p]),
            fresh_term(&mut fresh, Operator::BoolConst(true), universe, &[]),
            fresh_term(&mut fresh, operator(p), universe, &[]),
            fresh_term(&mut fresh, operator(p_a), universe, &[a]),
        ];
        let term = terms_with(&snapshot, &fresh);
        let identity: &[&[TermRef]] = &[&members];
        for root in well_sorted {
            assert_eq!(
                check_tagged_invariance(&[not_p, p_a, root], &[], &[], &members, identity, &term),
                Ok(()),
                "{root:?}"
            );
        }
        for root in ill_sorted {
            assert_eq!(
                check_tagged_invariance(&[not_p, p_a, root], &[], &[], &members, identity, &term),
                Err(CertificateError::InvalidSymmetryWitness),
                "{root:?}"
            );
        }
    }

    #[test]
    fn orbit_restriction_rejects_connectives_of_another_sort_than_the_query_booleans() {
        use super::super::schema::{AcceptedStepId, QfUfOrbitPermutationV1, StepId};

        let (_session, snapshot, members) = spelled(&["(or (= x a) (= x b) (= x c))"]);
        let [a, b, c] = members;
        let captured = captured_terms(&snapshot);
        let root = TermRef::Original(snapshot.assertions()[0].term);
        let argument =
            |reference, index| captured(reference).unwrap().arguments.nth(index).unwrap();
        let x = argument(argument(root, 1), 0);
        let universe = captured(a).unwrap().sort;
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        for (sort, expected) in [
            (snapshot.bool_sort(), None),
            (universe, Some(CertificateError::InvalidSymmetryWitness)),
        ] {
            let mut fresh = FreshTerms::default();
            let leaves =
                [a, b, c].map(|member| fresh_term(&mut fresh, Operator::Equal, sort, &[x, member]));
            let range = fresh_term(&mut fresh, Operator::Or, sort, &leaves);
            let term = terms_with(&snapshot, &fresh);
            let restriction = QfUfOrbitRestrictionV1 {
                binding: binding.clone(),
                block: QfUfOrbitBlockId::new(0),
                position: 0,
                permutation: QfUfOrbitPermutationV1 {
                    members: members.into(),
                    transposition: [b, a, c].into(),
                    cycle: [c, a, b].into(),
                },
                range_premise: AcceptedStepId::new(1, StepId::new(0)),
                candidate: x,
                fresh: a,
                clause: [Literal::positive(AtomRef::Term(leaves[0]))].into(),
            };
            assert_eq!(
                QfUfOrbitStateV1::default()
                    .check(&binding, &restriction, range, snapshot.bool_sort(), &term)
                    .err(),
                expected
            );
        }
    }

    #[test]
    fn orbit_checks_tell_an_unsupported_form_from_an_invalid_witness() {
        let unsupported = Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1);
        let invalid = Err(CertificateError::InvalidSymmetryWitness);
        for root in [
            "(=> p q)",
            "(xor p q)",
            "(P (ite p a b))",
            "(or (P x) (=> p (P a)))",
        ] {
            assert_eq!(swap_invariance(&[root]), unsupported, "{root}");
        }
        assert_eq!(swap_invariance(&["(P a)"]), invalid);

        let ite = "(ite p x (g x))";
        assert_eq!(
            spelled_range(ite, &format!("(or (= {ite} a) (= {ite} b))")),
            unsupported
        );
        assert_eq!(
            spelled_range("x", "(or (= x a) (= x b) (xor p q))"),
            invalid
        );
        assert_eq!(
            spelled_range("x", "(or (= x a) (= x (ite p b b)))"),
            invalid
        );
        assert_eq!(spelled_range("x", "(or (= x a) (= x (g b)))"), invalid);

        let (_session, snapshot, members) =
            spelled(&[&format!("(P {ite})"), "(P (g a))", "(distinct a b c)"]);
        let [candidate, plain] = [0, 1].map(|index| {
            TermRef::Original(
                snapshot
                    .term(snapshot.assertions()[index].term)
                    .unwrap()
                    .arguments[0],
            )
        });
        let term = captured_terms(&snapshot);
        assert_eq!(
            orbit_support(candidate, &members, &term).map(drop),
            unsupported
        );
        assert_eq!(orbit_support(plain, &members, &term), Ok(vec![members[0]]));
        assert_eq!(first_restriction(ite, 0, &[0]), unsupported);
    }

    use super::super::orbit_spellings::{self, Rng};

    /// Every term under `roots`, each argument before its user.
    fn subterms(
        roots: &[TermRef],
        term: &impl Fn(TermRef) -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>>,
    ) -> Vec<TermRef> {
        let mut order = Vec::new();
        let mut seen = HashSet::default();
        let mut pending = roots.iter().map(|&root| (root, false)).collect::<Vec<_>>();
        while let Some((current, expanded)) = pending.pop() {
            if expanded {
                order.push(current);
            } else if seen.insert(current) {
                pending.push((current, true));
                pending.extend(
                    term(current)
                        .unwrap()
                        .arguments
                        .map(|argument| (argument, false)),
                );
            }
        }
        order
    }

    /// Total functions for every declaration, drawn from a hash of the seed and arguments;
    /// `constants` overrides nullary symbols.
    struct Interpretation {
        seed: u64,
        domain: u64,
        constants: HashMap<usize, u32>,
    }

    impl Interpretation {
        fn value(&self, declaration: usize, boolean: bool, arguments: &[u32]) -> u32 {
            if let (true, Some(&value)) = (arguments.is_empty(), self.constants.get(&declaration)) {
                return value;
            }
            let mut hash = Rng::new(self.seed ^ ((declaration as u64) << 40)).next();
            for &argument in arguments {
                hash = Rng::new(hash ^ u64::from(argument)).next();
            }
            (hash % if boolean { 2 } else { self.domain }) as u32
        }
    }

    fn pairwise_distinct(values: &[u32]) -> bool {
        (1..values.len()).all(|index| !values[..index].contains(&values[index]))
    }

    /// The value of each of `order`, which lists every argument before its user.
    fn captured_values(
        order: &[TermRef],
        term: &impl Fn(TermRef) -> Option<OrbitTerm<std::vec::IntoIter<TermRef>>>,
        boolean: Sort,
        interpretation: &Interpretation,
    ) -> HashMap<TermRef, u32> {
        let mut values = HashMap::default();
        for &current in order {
            let data = term(current).unwrap();
            let arguments = data
                .arguments
                .map(|argument| values[&argument])
                .collect::<Vec<_>>();
            let value = match data.operator {
                Operator::BoolConst(constant) => u32::from(constant),
                Operator::Apply(declaration) => {
                    interpretation.value(declaration.index(), data.sort == boolean, &arguments)
                }
                Operator::Equal => u32::from(arguments[0] == arguments[1]),
                Operator::Distinct => u32::from(pairwise_distinct(&arguments)),
                Operator::Not => 1 - arguments[0],
                Operator::And => u32::from(arguments.iter().all(|&argument| argument == 1)),
                Operator::Or => u32::from(arguments.contains(&1)),
                operator => panic!("the generator does not print {operator:?}"),
            };
            values.insert(current, value);
        }
        values
    }

    fn canonical_value(
        arena: &QfUfOrbitCanonicalArenaV1,
        booleans: &HashMap<usize, bool>,
        interpretation: &Interpretation,
        id: usize,
    ) -> u32 {
        let value = |id| canonical_value(arena, booleans, interpretation, id);
        let values =
            |arguments: &[usize]| arguments.iter().map(|&id| value(id)).collect::<Vec<_>>();
        match &arena.nodes[id] {
            QfUfOrbitCanonicalTermV1::Bool(constant) => u32::from(*constant),
            QfUfOrbitCanonicalTermV1::Apply(declaration, arguments) => {
                interpretation.value(*declaration, booleans[declaration], &values(arguments))
            }
            QfUfOrbitCanonicalTermV1::Equal(arguments) => {
                u32::from(value(arguments[0]) == value(arguments[1]))
            }
            QfUfOrbitCanonicalTermV1::Not(argument) => 1 - value(*argument),
            QfUfOrbitCanonicalTermV1::And(arguments) => {
                u32::from(values(arguments).iter().all(|&value| value == 1))
            }
            QfUfOrbitCanonicalTermV1::Or(arguments) => u32::from(values(arguments).contains(&1)),
            QfUfOrbitCanonicalTermV1::Distinct(arguments) => {
                u32::from(pairwise_distinct(&values(arguments)))
            }
        }
    }

    #[test]
    fn orbit_canonical_forms_and_conjuncts_keep_their_value_in_every_interpretation() {
        let mut rng = Rng::new(0x0842_0001);
        let (mut folded, mut constant_roots) = (0, 0);
        for case in 0..400 {
            let script = orbit_spellings::folded_script(&mut rng);
            let (_session, snapshot, members) = captured(&script, orbit_spellings::ORBIT);
            let term = captured_terms(&snapshot);
            let boolean = snapshot.bool_sort();
            let roots = snapshot
                .assertions()
                .iter()
                .map(|assertion| TermRef::Original(assertion.term))
                .collect::<Vec<_>>();
            let order = subterms(&roots, &term);
            let declaration = |reference: TermRef| {
                let Some(Operator::Apply(declaration)) = term(reference).map(|data| data.operator)
                else {
                    panic!("an orbit member is a constant symbol");
                };
                declaration.index()
            };
            let booleans = order
                .iter()
                .filter_map(|&reference| {
                    let data = term(reference).unwrap();
                    let Operator::Apply(declaration) = data.operator else {
                        return None;
                    };
                    Some((declaration.index(), data.sort == boolean))
                })
                .collect::<HashMap<_, _>>();
            for images in [
                members,
                [members[1], members[0], members[2]],
                [members[2], members[0], members[1]],
            ] {
                let mut arena = QfUfOrbitCanonicalArenaV1::default();
                let mut memo = HashMap::default();
                let mut scratch = QfUfOrbitCanonicalScratchV1::default();
                let canonical = order
                    .iter()
                    .map(|&reference| {
                        canonicalize(
                            reference,
                            &members,
                            &images,
                            &term,
                            &mut arena,
                            &mut memo,
                            &mut scratch,
                        )
                        .unwrap()
                    })
                    .collect::<Vec<_>>();
                let conjuncts = canonical_term_set(
                    &roots,
                    &members,
                    &images,
                    &term,
                    &mut arena,
                    &mut memo,
                    &mut scratch,
                )
                .unwrap();
                folded += usize::from(arena.nodes.len() < order.len());
                constant_roots += roots
                    .iter()
                    .filter(|&&root| arena.constant(memo[&root]).is_some())
                    .count();
                for seed in 0..6 {
                    let direct = Interpretation {
                        seed: rng.next(),
                        domain: 1 + seed % 3,
                        constants: HashMap::default(),
                    };
                    let renamed = Interpretation {
                        constants: members
                            .iter()
                            .zip(images)
                            .map(|(&member, image)| {
                                (
                                    declaration(member),
                                    direct.value(declaration(image), false, &[]),
                                )
                            })
                            .collect(),
                        ..direct
                    };
                    let values = captured_values(&order, &term, boolean, &renamed);
                    for (&reference, &canonical) in order.iter().zip(&canonical) {
                        assert_eq!(
                            canonical_value(&arena, &booleans, &direct, canonical),
                            values[&reference],
                            "case {case} term {reference:?}: {script}"
                        );
                    }
                    assert_eq!(
                        conjuncts.iter().all(|&conjunct| {
                            canonical_value(&arena, &booleans, &direct, conjunct) == 1
                        }),
                        roots.iter().all(|root| values[root] == 1),
                        "case {case}: {script}"
                    );
                }
            }
        }
        assert!(
            folded > 1000 && constant_roots > 600,
            "{folded} {constant_roots}"
        );
    }

    /// The canonical identity of each of `terms`, for comparison with the identity that symmetry
    /// detection gives the same captured terms.
    pub(crate) fn captured_canonical_identities(
        snapshot: &crate::query::QuerySnapshot,
        members: &[TermRef],
        terms: &[TermRef],
    ) -> Result<Vec<usize>, CertificateError> {
        let term = captured_terms(snapshot);
        let mut arena = QfUfOrbitCanonicalArenaV1::default();
        let mut memo = HashMap::default();
        let mut scratch = QfUfOrbitCanonicalScratchV1::default();
        terms
            .iter()
            .map(|&reference| {
                canonicalize(
                    reference,
                    members,
                    members,
                    &term,
                    &mut arena,
                    &mut memo,
                    &mut scratch,
                )
            })
            .collect()
    }
}

#[cfg(test)]
#[path = "orbit_normal_verify_tests.rs"]
pub(super) mod orbit_normal_verify_tests;

#[cfg(test)]
#[path = "orbit_clause_verify_tests.rs"]
mod orbit_clause_verify_tests;

#[cfg(test)]
#[path = "symmetry_memo_tests.rs"]
mod symmetry_memo_tests;

#[cfg(test)]
#[path = "symmetry_gate_tests.rs"]
mod symmetry_gate_tests;

#[cfg(test)]
#[path = "symmetry_canonical_reference.rs"]
mod symmetry_canonical_reference;
