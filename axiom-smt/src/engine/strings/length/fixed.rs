//! Words of chosen lengths under word equations and memberships. Each
//! string variable's letters are positions; an equation of two
//! concatenations of the same length equates their positions one by one,
//! and a literal fixes the letters it covers. Each constrained variable
//! then reads a word of its length through its automaton, keeping the
//! letters already fixed, and fixes its positions to that word. A
//! position nothing fixes gets its class's own letter, drawn from letters
//! apart from the script's literals, so unrelated words differ.
//!
//! The words are a candidate only: the caller checks them on the original
//! assertions, and a failure here is an incompleteness, never a verdict.

use super::witness::{word_of_pattern, Letter, WitnessError};
use super::{LengthBudgets, Piece};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::NfaError;
use crate::regular_language::{CodePoint, Nfa};

/// The positions one construction lays out, all variables together.
pub(in crate::engine::strings) const POSITION_BOUND: u64 = 1 << 20;

/// One construction's input: a length and an automaton per string
/// variable, whether a membership constrains the variable, the word
/// equations, and the letters a free position prefers, in order.
pub(crate) struct FixedInput<'a> {
    pub(crate) lengths: &'a [u64],
    pub(crate) automata: &'a [Nfa],
    pub(crate) constrained: &'a [bool],
    pub(crate) equations: &'a [(Vec<Piece>, Vec<Piece>)],
    pub(crate) fresh: &'a [CodePoint],
}

/// Why no words were built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FixedFailure {
    /// The positions exceed the bound, or a word search its bounds.
    Bound,
    /// The two sides of an equation differ in length or in a fixed letter.
    Conflict,
    /// The variable's automaton reads no word of its length with the
    /// letters already fixed.
    NoWord {
        var: u32,
    },
    Automaton(NfaError),
}

/// The positions of every variable, merged into classes; a class has at
/// most one fixed letter.
struct Positions {
    parent: Vec<u32>,
    letter: Vec<Option<CodePoint>>,
    start: Vec<u64>,
}

/// One item of a side laid out letter by letter.
#[derive(Clone, Copy)]
enum Cell {
    Position(u32),
    Literal(CodePoint),
}

impl Positions {
    fn new(lengths: &[u64]) -> Result<Self, FixedFailure> {
        let mut start = Vec::with_capacity(lengths.len());
        let mut total = 0u64;
        for &length in lengths {
            start.push(total);
            total = total.saturating_add(length);
        }
        if total > POSITION_BOUND {
            return Err(FixedFailure::Bound);
        }
        let total = u32::try_from(total).map_err(|_| FixedFailure::Bound)?;
        Ok(Self {
            parent: (0..total).collect(),
            letter: vec![None; total as usize],
            start,
        })
    }

    fn find(&mut self, mut p: u32) -> u32 {
        while self.parent[p as usize] != p {
            let up = self.parent[self.parent[p as usize] as usize];
            self.parent[p as usize] = up;
            p = up;
        }
        p
    }

    fn fix(&mut self, p: u32, letter: CodePoint) -> Result<(), FixedFailure> {
        let root = self.find(p);
        match self.letter[root as usize] {
            Some(old) if old != letter => Err(FixedFailure::Conflict),
            _ => {
                self.letter[root as usize] = Some(letter);
                Ok(())
            }
        }
    }

    fn union(&mut self, a: u32, b: u32) -> Result<(), FixedFailure> {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return Ok(());
        }
        let letter = match (self.letter[a as usize], self.letter[b as usize]) {
            (Some(x), Some(y)) if x != y => return Err(FixedFailure::Conflict),
            (x, y) => x.or(y),
        };
        self.parent[b as usize] = a;
        self.letter[a as usize] = letter;
        Ok(())
    }

    fn cells(&self, side: &[Piece], lengths: &[u64]) -> Vec<Cell> {
        let mut out = Vec::new();
        for piece in side {
            match piece {
                Piece::Var(v) => {
                    let first = self.start[*v as usize];
                    let count = lengths[*v as usize];
                    out.extend((first..first + count).map(|p| Cell::Position(p as u32)));
                }
                Piece::Word(word) => out.extend(word.iter().map(|&c| Cell::Literal(c))),
            }
        }
        out
    }
}

/// One word per variable of the chosen lengths, every equation's two
/// sides the same word and every constrained variable's word read by its
/// automaton; or why the construction failed. The constrained variables
/// read their words shortest first; a variable that reads none is moved
/// ahead of the others and the construction starts over, at most once
/// per constrained variable.
pub(crate) fn fixed_words(
    input: &FixedInput<'_>,
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Vec<Vec<CodePoint>>, FixedFailure> {
    let constrained = |v: usize| input.constrained.get(v).copied().unwrap_or(false);
    let mut first: Vec<usize> = Vec::new();
    loop {
        let mut order: Vec<usize> = (0..input.lengths.len())
            .filter(|&v| constrained(v) && !first.contains(&v))
            .collect();
        order.sort_by_key(|&v| (input.lengths[v], v));
        let mut ahead = first.clone();
        ahead.extend(order);
        ahead.extend((0..input.lengths.len()).filter(|&v| !constrained(v)));
        match build_words(input, &ahead, budgets, control) {
            Err(FixedFailure::NoWord { var }) if !first.contains(&(var as usize)) => {
                first.insert(0, var as usize);
            }
            other => return other,
        }
    }
}

/// The positions of every variable of the chosen `lengths` with each
/// equation's two sides equated letter by letter.
fn lay_out(
    lengths: &[u64],
    equations: &[&(Vec<Piece>, Vec<Piece>)],
) -> Result<Positions, FixedFailure> {
    let mut positions = Positions::new(lengths)?;
    for (lhs, rhs) in equations {
        let (left, right) = (positions.cells(lhs, lengths), positions.cells(rhs, lengths));
        if left.len() != right.len() {
            return Err(FixedFailure::Conflict);
        }
        for (a, b) in left.into_iter().zip(right) {
            match (a, b) {
                (Cell::Position(a), Cell::Position(b)) => positions.union(a, b)?,
                (Cell::Position(p), Cell::Literal(c)) | (Cell::Literal(c), Cell::Position(p)) => {
                    positions.fix(p, c)?
                }
                (Cell::Literal(a), Cell::Literal(b)) if a != b => {
                    return Err(FixedFailure::Conflict)
                }
                (Cell::Literal(_), Cell::Literal(_)) => {}
            }
        }
    }
    Ok(positions)
}

/// One letter of a side: its piece and its offset in the piece.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Spot {
    pub(crate) piece: usize,
    pub(crate) offset: u64,
}

/// One equation's statement that the letter at `left` on its left side is
/// the letter at `right` on its right side, both at the same distance from
/// the start of their side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Alignment {
    pub(crate) equation: usize,
    pub(crate) left: Spot,
    pub(crate) right: Spot,
}

/// One alignment of an explanation, with whether the chain of equal
/// letters enters it at its left spot and leaves at its right one.
pub(crate) type Step = (Alignment, bool);

/// The layout again, with each union and each fixed letter kept with the
/// alignment that made it, to explain a clash.
struct Explaining {
    positions: Positions,
    /// Per class root: the position its letter was fixed at, why, and
    /// whether that position's spot is the left one.
    source: Vec<Option<(u32, Alignment, bool)>>,
    edges: Vec<(u32, u32, Alignment)>,
}

/// One item of a side with the spot it is at.
fn spotted(positions: &Positions, side: &[Piece], lengths: &[u64]) -> Vec<(Cell, Spot)> {
    let mut out = Vec::new();
    for (piece, part) in side.iter().enumerate() {
        match part {
            Piece::Var(v) => {
                let first = positions.start[*v as usize];
                let count = lengths[*v as usize];
                out.extend((0..count).map(|offset| {
                    (
                        Cell::Position((first + offset) as u32),
                        Spot { piece, offset },
                    )
                }));
            }
            Piece::Word(word) => out.extend(
                word.iter()
                    .zip(0u64..)
                    .map(|(&c, offset)| (Cell::Literal(c), Spot { piece, offset })),
            ),
        }
    }
    out
}

impl Explaining {
    /// The alignments that join position `from` to position `to`, in
    /// order from `from`.
    fn path(&self, from: u32, to: u32) -> Vec<Step> {
        let mut next: FxHashMap<u32, Vec<(u32, usize)>> = FxHashMap::default();
        for (e, &(a, b, _)) in self.edges.iter().enumerate() {
            next.entry(a).or_default().push((b, e));
            next.entry(b).or_default().push((a, e));
        }
        let mut reached: FxHashMap<u32, Option<(u32, usize)>> = FxHashMap::default();
        reached.insert(from, None);
        let mut frontier = vec![from];
        while !frontier.is_empty() && !reached.contains_key(&to) {
            let mut further = Vec::new();
            for p in frontier {
                for &(q, e) in next.get(&p).map(Vec::as_slice).unwrap_or(&[]) {
                    if let std::collections::hash_map::Entry::Vacant(slot) = reached.entry(q) {
                        slot.insert(Some((p, e)));
                        further.push(q);
                    }
                }
            }
            frontier = further;
        }
        let mut out = Vec::new();
        let mut at = to;
        while let Some(&Some((back, e))) = reached.get(&at) {
            let (left, _, alignment) = self.edges[e];
            out.push((alignment, left == back));
            at = back;
        }
        out.reverse();
        out
    }

    /// Fixes position `p`, at the left spot of `why` when `left`, to
    /// `letter`.
    fn fix(&mut self, p: u32, letter: CodePoint, why: Alignment, left: bool) -> Option<Vec<Step>> {
        let root = self.positions.find(p) as usize;
        match (self.positions.letter[root], self.source[root]) {
            (Some(old), Some((from, first, first_left))) if old != letter => {
                let mut out = vec![(first, !first_left)];
                out.extend(self.path(from, p));
                out.push((why, left));
                Some(out)
            }
            (Some(_), _) => None,
            (None, _) => {
                self.positions.letter[root] = Some(letter);
                self.source[root] = Some((p, why, left));
                None
            }
        }
    }

    fn union(&mut self, a: u32, b: u32, why: Alignment) -> Option<Vec<Step>> {
        self.edges.push((a, b, why));
        let (ra, rb) = (
            self.positions.find(a) as usize,
            self.positions.find(b) as usize,
        );
        if ra == rb {
            return None;
        }
        match (self.source[ra], self.source[rb]) {
            (Some((from, first, first_left)), Some((to, last, last_left)))
                if self.positions.letter[ra] != self.positions.letter[rb] =>
            {
                let mut out = vec![(first, !first_left)];
                out.extend(self.path(from, to));
                out.push((last, last_left));
                return Some(out);
            }
            _ => {}
        }
        self.positions.parent[rb] = ra as u32;
        if self.source[ra].is_none() {
            self.source[ra] = self.source[rb];
            self.positions.letter[ra] = self.positions.letter[rb];
        }
        None
    }
}

/// Why `equations` have no words at all of the chosen `lengths`: the chain
/// of alignments that carries one letter of a word, through equal letters
/// of variables, to a different letter of a word. It starts at a word's
/// spot and ends at one. `None` when the equations have words of these
/// lengths, or their sides differ in length.
pub(crate) fn explained_conflict(
    lengths: &[u64],
    equations: &[(Vec<Piece>, Vec<Piece>)],
) -> Result<Option<Vec<Step>>, FixedFailure> {
    let positions = Positions::new(lengths)?;
    let classes = positions.parent.len();
    let mut explaining = Explaining {
        positions,
        source: vec![None; classes],
        edges: Vec::new(),
    };
    for (equation, (lhs, rhs)) in equations.iter().enumerate() {
        let left = spotted(&explaining.positions, lhs, lengths);
        let right = spotted(&explaining.positions, rhs, lengths);
        if left.len() != right.len() {
            return Ok(None);
        }
        for ((a, left), (b, right)) in left.into_iter().zip(right) {
            let why = Alignment {
                equation,
                left,
                right,
            };
            let clash = match (a, b) {
                (Cell::Position(a), Cell::Position(b)) => explaining.union(a, b, why),
                (Cell::Position(p), Cell::Literal(c)) => explaining.fix(p, c, why, true),
                (Cell::Literal(c), Cell::Position(p)) => explaining.fix(p, c, why, false),
                (Cell::Literal(a), Cell::Literal(b)) if a != b => Some(vec![(why, true)]),
                (Cell::Literal(_), Cell::Literal(_)) => None,
            };
            if clash.is_some() {
                return Ok(clash);
            }
        }
    }
    Ok(None)
}

/// The construction with the variables reading their words in `order`.
fn build_words(
    input: &FixedInput<'_>,
    order: &[usize],
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Vec<Vec<CodePoint>>, FixedFailure> {
    let equations: Vec<&(Vec<Piece>, Vec<Piece>)> = input.equations.iter().collect();
    let mut positions = lay_out(input.lengths, &equations)?;
    // A class's own letter: the fresh letters in turn, by class root.
    let own = |root: u32| -> CodePoint {
        match input.fresh {
            [] => CodePoint::new(0).expect("zero is a code point"),
            fresh => fresh[root as usize % fresh.len()],
        }
    };
    for &v in order {
        control
            .poll()
            .map_err(|r| FixedFailure::Automaton(NfaError::Stopped(r)))?;
        let first = positions.start[v];
        let count = input.lengths[v];
        let mut pattern = Vec::with_capacity(count as usize);
        for p in first..first + count {
            let root = positions.find(p as u32);
            pattern.push(match positions.letter[root as usize] {
                Some(letter) => Letter::Fixed(letter),
                None => Letter::Prefer(own(root)),
            });
        }
        let var = v as u32;
        let word = match input.automata.get(v) {
            Some(nfa) => match word_of_pattern(nfa, &pattern, budgets, control) {
                Ok(Some(word)) => word,
                Ok(None) => return Err(FixedFailure::NoWord { var }),
                Err(WitnessError::Bound) => return Err(FixedFailure::Bound),
                Err(WitnessError::Automaton(e)) => return Err(FixedFailure::Automaton(e)),
            },
            None => return Err(FixedFailure::NoWord { var }),
        };
        for (p, &letter) in (first..first + count).zip(&word) {
            positions.fix(p as u32, letter)?;
        }
    }
    let mut words = Vec::with_capacity(input.lengths.len());
    for v in 0..input.lengths.len() {
        let first = positions.start[v];
        let mut word = Vec::with_capacity(input.lengths[v] as usize);
        for p in first..first + input.lengths[v] {
            let root = positions.find(p as u32);
            word.push(positions.letter[root as usize].unwrap_or_else(|| own(root)));
        }
        words.push(word);
    }
    Ok(words)
}

#[cfg(test)]
#[path = "fixed_tests.rs"]
mod tests;
