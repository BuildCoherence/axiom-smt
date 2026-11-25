use super::*;

const IDENTITY_SLOTS: usize = 2;
const SLOTS_PER_TERM: usize = 8;
const INITIAL_SLOTS: usize = 1024;

#[derive(Default)]
pub(super) struct TermStamps {
    dense: Vec<Option<(u64, usize)>>,
    dense_count: usize,
    original_owner: Option<(u64, u64)>,
    sparse: HashMap<TermRef, usize>,
    #[cfg(test)]
    reference: HashMap<TermRef, usize>,
}

impl TermStamps {
    pub(super) fn len(&self) -> usize {
        self.dense_count + self.sparse.len()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn clear(&mut self) {
        self.dense.clear();
        self.dense_count = 0;
        self.original_owner = None;
        self.sparse.clear();
        #[cfg(test)]
        self.reference.clear();
    }

    pub(super) fn insert(&mut self, term: TermRef, stamp: usize) -> Option<usize> {
        #[cfg(test)]
        let expected = self.reference.insert(term, stamp);
        let result = self.insert_current(term, stamp);
        #[cfg(test)]
        {
            assert_eq!(result, expected);
            assert_eq!(self.len(), self.reference.len());
        }
        result
    }

    fn insert_current(&mut self, term: TermRef, stamp: usize) -> Option<usize> {
        let (index, fresh, incarnation) = match term {
            TermRef::Original(original) => {
                let (context, generation, incarnation, index) = original.identity_key();
                if *self.original_owner.get_or_insert((context, generation))
                    != (context, generation)
                {
                    return self.sparse.insert(term, stamp);
                }
                (index as usize, false, incarnation)
            }
            TermRef::Fresh(term) => (term.index() as usize, true, 0),
        };
        let slot = index
            .checked_mul(IDENTITY_SLOTS)
            .and_then(|index| index.checked_add(usize::from(fresh)));
        let limit = self
            .len()
            .saturating_mul(SLOTS_PER_TERM)
            .saturating_add(INITIAL_SLOTS);
        if let Some(slot) = slot.filter(|&slot| slot < limit) {
            if self.dense.len() <= slot {
                self.dense.resize(slot + 1, None);
            }
            match &mut self.dense[slot] {
                Some((known, previous)) if *known == incarnation => {
                    return Some(std::mem::replace(previous, stamp));
                }
                entry @ None => {
                    *entry = Some((incarnation, stamp));
                    self.dense_count += 1;
                    return self.sparse.remove(&term);
                }
                Some(_) => {}
            }
        }
        self.sparse.insert(term, stamp)
    }

    #[cfg(test)]
    pub(super) fn hasher(&self) -> &std::hash::BuildHasherDefault<super::super::hash::IdHasher> {
        self.sparse.hasher()
    }
}

#[cfg(test)]
#[path = "symmetry_stamps_tests.rs"]
mod tests;
