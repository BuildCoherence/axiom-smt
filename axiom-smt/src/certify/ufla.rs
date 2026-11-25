//! The checked kernel of the theory lemmas a refinement route adds beside its original roots. A
//! record names one schema and the terms it reads by their keys; the kernel builds every premise,
//! conclusion and clause itself, and admits a round's lemma list only when it is exactly the
//! clauses its records derive, in record order and clause order, with no extra or missing clause.
//! A malformed record is refused; a different well-formed record derives its own valid instance.
//! Each record is elementary: read over write, read congruence and extensionality each name one
//! store, one pair of reads or one pair of arrays, and no record states a path or a transitive
//! closure. Each unordered pair of arrays has its own witness index, allocated in record order;
//! a pair's terms may hold only witnesses allocated before it, which the kernel reads from the
//! terms themselves.

use std::collections::HashMap;

/// The term graph a record's keys name. Keys are hash-consed: equal keys are one term.
pub(crate) trait LemmaTerms {
    /// The declared function and the arguments of `term`, when it applies a declared function.
    fn application(&self, term: u32) -> Option<(&str, &[u32])>;
    /// Whether `term` is Boolean.
    fn is_boolean(&self, term: u32) -> bool;
    /// The equality atom of two scalar terms: one atom for both orders.
    fn equality(&mut self, left: u32, right: u32) -> u32;
    /// The implication from every premise, conjoined, to `conclusion`; `conclusion` alone without
    /// premises.
    fn implication(&mut self, premises: Vec<u32>, conclusion: u32) -> u32;
    /// The negation of a Boolean term.
    fn negation(&mut self, term: u32) -> u32;
    /// The array, index and element of `term`, when it is a store.
    fn store(&self, term: u32) -> Option<(u32, u32, u32)>;
    /// The array and index of `term`, when it is a select.
    fn select(&self, term: u32) -> Option<(u32, u32)>;
    /// Whether `term` is an array.
    fn is_array(&self, term: u32) -> bool;
    /// The operands of a built-in equality between arrays of one sort.
    fn array_equality(&self, _term: u32) -> Option<&[u32]> {
        None
    }
    /// The select of `array` at `index`.
    fn read(&mut self, array: u32, index: u32) -> u32;
    /// The witness index numbered `number`: a fresh integer constant no input names.
    fn witness(&mut self, number: u32) -> u32;
    /// The numbers of the witness indices occurring in `term`.
    fn witnesses_in(&self, term: u32) -> Vec<u32>;
}

/// One lemma request, by schema and term keys only.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum LemmaRecord {
    /// Congruence of two applications of one declared function: the arguments equal position by
    /// position imply equal results.
    Congruence { first: u32, second: u32 },
    /// Read over write, hit: `select(store(a, i, v), j)` is `v` when `i = j`.
    RowHit { read: u32 },
    /// Read over write, miss: `select(store(a, i, v), j)` is `select(a, j)` unless `i = j`.
    RowMiss { read: u32 },
    /// Read congruence: `select(a, i)` and `select(b, j)` are equal when `i = j` and `a = b`.
    ReadCongruence { first: u32, second: u32 },
    /// Equivalence of a reversed array equality and its canonical orientation.
    ArrayEqualityOrientation { equality: u32 },
    /// Extensionality: arrays `a` and `b` are equal when they agree at the pair's own witness.
    Extensionality { left: u32, right: u32 },
}

/// The witness index of each unordered pair of arrays, numbered in allocation order. A pair keeps
/// its number for the whole check; no two pairs share one.
#[derive(Clone, Debug, Default)]
pub(crate) struct Witnesses {
    pairs: Vec<(u32, u32)>,
    numbers: HashMap<(u32, u32), u32>,
}

impl Witnesses {
    /// The already allocated witness number of an unordered pair.
    pub(crate) fn lookup(&self, left: u32, right: u32) -> Option<u32> {
        self.numbers
            .get(&(left.min(right), left.max(right)))
            .copied()
    }

    /// The number of the pair `{left, right}`, allocated when the pair is new. A pair whose terms
    /// hold its own witness or a witness not yet allocated is refused.
    pub(crate) fn number(
        &mut self,
        terms: &impl LemmaTerms,
        left: u32,
        right: u32,
    ) -> Result<u32, LemmaRefusal> {
        let pair = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        if let Some(&number) = self.numbers.get(&pair) {
            return Ok(number);
        }
        let next = u32::try_from(self.pairs.len()).map_err(|_| LemmaRefusal::Witness)?;
        for term in [pair.0, pair.1] {
            if terms
                .witnesses_in(term)
                .iter()
                .any(|&number| number >= next)
            {
                return Err(LemmaRefusal::Witness);
            }
        }
        self.pairs.push(pair);
        self.numbers.insert(pair, next);
        Ok(next)
    }

    /// Checks the registry against the terms: one number per pair and one pair per number, each
    /// pair's terms holding only witnesses numbered below its own.
    pub(crate) fn audit(&self, terms: &impl LemmaTerms) -> Result<(), LemmaRefusal> {
        if self.numbers.len() != self.pairs.len() {
            return Err(LemmaRefusal::Witness);
        }
        for (number, &pair) in self.pairs.iter().enumerate() {
            let number = u32::try_from(number).map_err(|_| LemmaRefusal::Witness)?;
            if self.numbers.get(&pair) != Some(&number) || pair.0 > pair.1 {
                return Err(LemmaRefusal::Witness);
            }
            for term in [pair.0, pair.1] {
                if terms.witnesses_in(term).iter().any(|&w| w >= number) {
                    return Err(LemmaRefusal::Witness);
                }
            }
        }
        Ok(())
    }
}

/// Why a record or a round's lemma list is refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LemmaRefusal {
    /// The term is not an application of a declared function.
    NotAnApplication(u32),
    /// The two applications apply different functions.
    Declaration,
    /// The two applications have different arities.
    Arity,
    /// The record names one application twice: no lemma.
    Identical,
    /// An argument is Boolean: congruence reads scalar arguments only.
    BooleanArgument(u32),
    /// The lemma list holds `actual` clauses where the records derive `expected`.
    Count { expected: usize, actual: usize },
    /// The clause at this position of the lemma list is not the one its record derives.
    Clause(usize),
    /// The term is not a select of a store.
    NotAReadOverWrite(u32),
    /// The term is not a select.
    NotARead(u32),
    /// The term is not an array.
    NotAnArray(u32),
    /// The term is not a built-in equality between arrays of one sort.
    NotAnArrayEquality(u32),
    /// A pair's terms hold its own witness or a later one, or the registry is not one-to-one.
    Witness,
}

/// The clauses `record` derives, in clause order: a congruence gives one for a scalar result and
/// two for a Boolean one; array equality orientation gives both directions of its equivalence.
/// Every other array schema gives one clause.
/// Extensionality reads the pair's witness from `witnesses`, allocating it for a new pair.
pub(crate) fn derive(
    terms: &mut impl LemmaTerms,
    witnesses: &mut Witnesses,
    record: LemmaRecord,
) -> Result<Vec<u32>, LemmaRefusal> {
    let (first, second) = match record {
        LemmaRecord::Congruence { first, second } => (first, second),
        LemmaRecord::RowHit { read } => {
            let (store, j) = terms.select(read).ok_or(LemmaRefusal::NotARead(read))?;
            let (_, i, v) = terms
                .store(store)
                .ok_or(LemmaRefusal::NotAReadOverWrite(read))?;
            let premises = if i == j {
                Vec::new()
            } else {
                vec![terms.equality(i, j)]
            };
            let conclusion = terms.equality(read, v);
            return Ok(vec![terms.implication(premises, conclusion)]);
        }
        LemmaRecord::RowMiss { read } => {
            let (store, j) = terms.select(read).ok_or(LemmaRefusal::NotARead(read))?;
            let (base, i, _) = terms
                .store(store)
                .ok_or(LemmaRefusal::NotAReadOverWrite(read))?;
            // One index on both sides: the store's element is read, never the base's.
            if i == j {
                return Err(LemmaRefusal::Identical);
            }
            let same = terms.equality(i, j);
            let differ = terms.negation(same);
            let below = terms.read(base, j);
            let conclusion = terms.equality(read, below);
            return Ok(vec![terms.implication(vec![differ], conclusion)]);
        }
        LemmaRecord::ReadCongruence { first, second } => {
            if first == second {
                return Err(LemmaRefusal::Identical);
            }
            let (a, i) = terms.select(first).ok_or(LemmaRefusal::NotARead(first))?;
            let (b, j) = terms.select(second).ok_or(LemmaRefusal::NotARead(second))?;
            let mut premises = Vec::new();
            if i != j {
                premises.push(terms.equality(i, j));
            }
            if a != b {
                premises.push(terms.equality(a, b));
            }
            let conclusion = terms.equality(first, second);
            return Ok(vec![terms.implication(premises, conclusion)]);
        }
        LemmaRecord::ArrayEqualityOrientation { equality } => {
            let (left, right) = match terms
                .array_equality(equality)
                .ok_or(LemmaRefusal::NotAnArrayEquality(equality))?
            {
                [left, right] => (*left, *right),
                _ => return Err(LemmaRefusal::Arity),
            };
            if left == right {
                return Err(LemmaRefusal::Identical);
            }
            let canonical = terms.equality(left, right);
            if canonical == equality {
                return Err(LemmaRefusal::Identical);
            }
            let forward = terms.implication(vec![equality], canonical);
            let backward = terms.implication(vec![canonical], equality);
            return Ok(vec![forward, backward]);
        }
        LemmaRecord::Extensionality { left, right } => {
            if left == right {
                return Err(LemmaRefusal::Identical);
            }
            for array in [left, right] {
                if !terms.is_array(array) {
                    return Err(LemmaRefusal::NotAnArray(array));
                }
            }
            let number = witnesses.number(terms, left, right)?;
            let witness = terms.witness(number);
            let (a, b) = if left <= right {
                (left, right)
            } else {
                (right, left)
            };
            let (at_a, at_b) = (terms.read(a, witness), terms.read(b, witness));
            let agree = terms.equality(at_a, at_b);
            let equal = terms.equality(a, b);
            return Ok(vec![terms.implication(vec![agree], equal)]);
        }
    };
    if first == second {
        return Err(LemmaRefusal::Identical);
    }
    let (head, left) = terms
        .application(first)
        .map(|(head, arguments)| (head.to_owned(), arguments.to_vec()))
        .ok_or(LemmaRefusal::NotAnApplication(first))?;
    let (other, right) = terms
        .application(second)
        .ok_or(LemmaRefusal::NotAnApplication(second))?;
    if head != other {
        return Err(LemmaRefusal::Declaration);
    }
    let right = right.to_vec();
    if left.len() != right.len() {
        return Err(LemmaRefusal::Arity);
    }
    let mut premises = Vec::new();
    for (&x, &y) in left.iter().zip(&right) {
        for argument in [x, y] {
            if terms.is_boolean(argument) {
                return Err(LemmaRefusal::BooleanArgument(argument));
            }
        }
        // A position with one argument on both sides needs no premise.
        if x != y {
            premises.push(terms.equality(x, y));
        }
    }
    Ok(if terms.is_boolean(first) {
        let forward = terms.implication(vec![first], second);
        let backward = terms.implication(vec![second], first);
        vec![
            terms.implication(premises.clone(), forward),
            terms.implication(premises, backward),
        ]
    } else {
        let conclusion = terms.equality(first, second);
        vec![terms.implication(premises, conclusion)]
    })
}

/// Admits `lemmas` as the clauses `records` derive: every record re-derived, and the list equal to
/// their clauses in order, so each lemma row has exactly one record and one clause of it.
pub(crate) fn admit(
    terms: &mut impl LemmaTerms,
    records: &[LemmaRecord],
    lemmas: &[u32],
) -> Result<(), LemmaRefusal> {
    let mut expected = Vec::with_capacity(lemmas.len());
    let mut witnesses = Witnesses::default();
    for &record in records {
        expected.extend(derive(terms, &mut witnesses, record)?);
    }
    witnesses.audit(terms)?;
    if expected.len() != lemmas.len() {
        return Err(LemmaRefusal::Count {
            expected: expected.len(),
            actual: lemmas.len(),
        });
    }
    match expected.iter().zip(lemmas).position(|(e, a)| e != a) {
        Some(position) => Err(LemmaRefusal::Clause(position)),
        None => Ok(()),
    }
}
