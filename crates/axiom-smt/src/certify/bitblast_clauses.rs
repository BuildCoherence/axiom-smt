use std::ops::Index;
use std::sync::Arc;

use crate::certify::bitblast_work::{Work, WorkError};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Storage<T> {
    literals: Vec<T>,
    ends: Vec<usize>,
}

/// Ordered clauses in one literal arena, including empty and malformed rows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Clauses<T> {
    storage: Arc<Storage<T>>,
}

impl<T> Default for Clauses<T> {
    fn default() -> Self {
        Self {
            storage: Arc::new(Storage {
                literals: Vec::new(),
                ends: Vec::new(),
            }),
        }
    }
}

impl<T> Clauses<T> {
    pub(crate) fn with_capacity(
        clauses: usize,
        literals: usize,
        work: &Work<'_>,
    ) -> Result<Self, WorkError> {
        Ok(Self {
            storage: Arc::new(Storage {
                literals: work.vector(literals)?,
                ends: work.vector(clauses)?,
            }),
        })
    }

    pub(crate) fn len(&self) -> usize {
        self.storage.ends.len()
    }

    pub(crate) fn literal_count(&self) -> usize {
        self.storage.literals.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.storage.ends.is_empty()
    }

    pub(crate) fn get(&self, index: usize) -> Option<&[T]> {
        let end = *self.storage.ends.get(index)?;
        let start = index.checked_sub(1).map_or(0, |i| self.storage.ends[i]);
        Some(&self.storage.literals[start..end])
    }

    pub(crate) fn iter(&self) -> Iter<'_, T> {
        Iter {
            clauses: ClauseView::Flat(self),
            front: 0,
            back: self.len(),
        }
    }
}

impl<T: Copy> Clauses<T> {
    pub(crate) fn writer(&mut self, work: &mut Work<'_>) -> Result<&mut Storage<T>, WorkError> {
        if Arc::get_mut(&mut self.storage).is_none() {
            self.storage = Arc::new(Storage {
                literals: work.copy(&self.storage.literals)?,
                ends: work.copy(&self.storage.ends)?,
            });
        }
        Ok(Arc::get_mut(&mut self.storage).expect("unique clause storage"))
    }

    pub(crate) fn append(&mut self, clause: &[T], work: &mut Work<'_>) -> Result<(), WorkError> {
        self.writer(work)?.append(clause, work)
    }

    pub(crate) fn truncate(&mut self, count: usize) {
        if count >= self.len() {
            return;
        }
        let storage = Arc::make_mut(&mut self.storage);
        let literals = count.checked_sub(1).map_or(0, |i| storage.ends[i]);
        storage.literals.truncate(literals);
        storage.ends.truncate(count);
    }
}

impl<T: Copy> Storage<T> {
    pub(crate) fn append(&mut self, clause: &[T], work: &mut Work<'_>) -> Result<(), WorkError> {
        work.grow(&mut self.literals, clause.len())?;
        work.grow(&mut self.ends, 1)?;
        self.literals.extend_from_slice(clause);
        self.ends.push(self.literals.len());
        Ok(())
    }

    pub(crate) fn append_mapped<U>(
        &mut self,
        clause: &[U],
        mut map: impl FnMut(&U) -> T,
        work: &mut Work<'_>,
    ) -> Result<(), WorkError> {
        work.grow(&mut self.literals, clause.len())?;
        work.grow(&mut self.ends, 1)?;
        let start = self.literals.len();
        for literal in clause {
            if let Err(error) = work.step() {
                self.literals.truncate(start);
                return Err(error);
            }
            self.literals.push(map(literal));
        }
        self.ends.push(self.literals.len());
        Ok(())
    }
}

impl<T> Index<usize> for Clauses<T> {
    type Output = [T];

    fn index(&self, index: usize) -> &Self::Output {
        self.get(index).expect("clause index in range")
    }
}

impl<'a, T> IntoIterator for &'a Clauses<T> {
    type Item = &'a [T];
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(crate) struct Iter<'a, T> {
    clauses: ClauseView<'a, T>,
    front: usize,
    back: usize,
}

#[derive(Debug)]
pub(crate) enum ClauseView<'a, T> {
    Flat(&'a Clauses<T>),
    Rows(&'a [Vec<T>]),
}

impl<T> Copy for ClauseView<'_, T> {}
impl<T> Clone for ClauseView<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, T> ClauseView<'a, T> {
    pub(crate) fn len(self) -> usize {
        match self {
            Self::Flat(rows) => rows.len(),
            Self::Rows(rows) => rows.len(),
        }
    }

    fn get(self, index: usize) -> Option<&'a [T]> {
        match self {
            Self::Flat(rows) => rows.get(index),
            Self::Rows(rows) => rows.get(index).map(Vec::as_slice),
        }
    }
}

impl<'a, T> IntoIterator for ClauseView<'a, T> {
    type Item = &'a [T];
    type IntoIter = Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        Iter {
            clauses: self,
            front: 0,
            back: self.len(),
        }
    }
}

impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a [T];

    fn next(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        let clause = self.clauses.get(self.front);
        self.front += 1;
        clause
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.back - self.front;
        (remaining, Some(remaining))
    }
}

impl<T> DoubleEndedIterator for Iter<'_, T> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front == self.back {
            return None;
        }
        self.back -= 1;
        self.clauses.get(self.back)
    }
}

impl<T> ExactSizeIterator for Iter<'_, T> {}

#[cfg(test)]
impl<T: Copy> From<Vec<Vec<T>>> for Clauses<T> {
    fn from(rows: Vec<Vec<T>>) -> Self {
        let mut storage = Storage {
            literals: Vec::new(),
            ends: Vec::with_capacity(rows.len()),
        };
        for row in rows {
            storage.literals.extend_from_slice(&row);
            storage.ends.push(storage.literals.len());
        }
        Self {
            storage: Arc::new(storage),
        }
    }
}

#[cfg(test)]
impl<T: Copy> Clauses<T> {
    pub(crate) fn to_vec(&self) -> Vec<Vec<T>> {
        self.iter().map(<[T]>::to_vec).collect()
    }

    pub(crate) fn push(&mut self, row: Vec<T>) {
        let storage = Arc::make_mut(&mut self.storage);
        storage.literals.extend_from_slice(&row);
        storage.ends.push(storage.literals.len());
    }

    pub(crate) fn pop(&mut self) -> Option<Vec<T>> {
        let row = self.get(self.len().checked_sub(1)?)?.to_vec();
        self.truncate(self.len() - 1);
        Some(row)
    }

    pub(crate) fn remove(&mut self, index: usize) -> Vec<T> {
        let mut rows = self.to_vec();
        let row = rows.remove(index);
        *self = rows.into();
        row
    }

    pub(crate) fn replace(&mut self, index: usize, row: Vec<T>) {
        let mut rows = self.to_vec();
        rows[index] = row;
        *self = rows.into();
    }

    pub(crate) fn insert(&mut self, index: usize, row: Vec<T>) {
        let mut rows = self.to_vec();
        rows.insert(index, row);
        *self = rows.into();
    }

    pub(crate) fn reverse(&mut self) {
        let mut rows = self.to_vec();
        rows.reverse();
        *self = rows.into();
    }

    pub(crate) fn splice(
        &mut self,
        range: std::ops::Range<usize>,
        rows: impl IntoIterator<Item = Vec<T>>,
    ) {
        let mut existing = self.to_vec();
        existing.splice(range, rows);
        *self = existing.into();
    }

    pub(crate) fn clear(&mut self) {
        *self = Self::default();
    }

    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = &mut [T]> {
        let storage = Arc::make_mut(&mut self.storage);
        let mut literals = storage.literals.as_mut_slice();
        let mut previous = 0;
        storage.ends.iter().map(move |&end| {
            let (row, rest) = std::mem::take(&mut literals).split_at_mut(end - previous);
            literals = rest;
            previous = end;
            row
        })
    }
}

#[cfg(test)]
impl<T: Copy> Extend<Vec<T>> for Clauses<T> {
    fn extend<I: IntoIterator<Item = Vec<T>>>(&mut self, rows: I) {
        for row in rows {
            self.push(row);
        }
    }
}

#[cfg(test)]
impl<T: Copy> FromIterator<Vec<T>> for Clauses<T> {
    fn from_iter<I: IntoIterator<Item = Vec<T>>>(rows: I) -> Self {
        let mut clauses = Self::default();
        clauses.extend(rows);
        clauses
    }
}

#[cfg(test)]
impl<T: PartialEq> PartialEq<Vec<Vec<T>>> for &Clauses<T> {
    fn eq(&self, other: &Vec<Vec<T>>) -> bool {
        self.iter().eq(other.iter().map(Vec::as_slice))
    }
}

#[cfg(test)]
impl<T: Copy> std::ops::IndexMut<usize> for Clauses<T> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        let storage = Arc::make_mut(&mut self.storage);
        let start = index.checked_sub(1).map_or(0, |i| storage.ends[i]);
        let end = storage.ends[index];
        &mut storage.literals[start..end]
    }
}

#[cfg(test)]
impl<T: PartialEq> PartialEq<Vec<Vec<T>>> for Clauses<T> {
    fn eq(&self, other: &Vec<Vec<T>>) -> bool {
        self.iter().eq(other.iter().map(Vec::as_slice))
    }
}

#[cfg(test)]
impl<T: PartialEq> PartialEq<[Vec<T>]> for Clauses<T> {
    fn eq(&self, other: &[Vec<T>]) -> bool {
        self.iter().eq(other.iter().map(Vec::as_slice))
    }
}

#[cfg(test)]
#[path = "bitblast_clauses_tests.rs"]
mod tests;
