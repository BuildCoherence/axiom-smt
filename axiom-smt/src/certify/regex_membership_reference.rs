//! The interval-method membership kernel the relation kernel replaced, kept
//! as the reference of the differential tests: for the given word,
//! membership of every interval `[i, j)` of the word in every node is
//! computed, memoized, and resolved by a worklist. It counts its inner-loop
//! steps so the tests can set the work it does against the charge it was
//! given.

use std::cell::Cell;

use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;

/// A structurally malformed input the kernel refuses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegexInvalid {
    /// A `re.range` endpoint that is not exactly one code point.
    RangeEndpointNotSingleton,
    /// A child id not strictly lower than the id the node receives:
    /// every child must precede its parent in the table.
    ChildNotLower,
    /// An n-ary constructor with fewer than two children.
    NaryTooFew,
}

/// The operation running when a bound refused to expand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegexOperation {
    /// Whole-word membership over the node table.
    Membership,
    /// The count-aware split set for a power or loop operand.
    Splits,
}

/// The budget bound that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegexBound {
    /// The memo table (nodes times intervals) would exceed the caller's bound.
    MemoEntries,
    /// The split bitset for a power or loop operand would exceed the bound.
    Splits,
}

/// The three distinct outcomes of a budgeted membership evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegexError {
    Invalid(RegexInvalid),
    Stopped(StopReason),
    Incomplete {
        operation: RegexOperation,
        bound: RegexBound,
    },
}

/// The caller's bound on the number of memo entries (nodes times intervals)
/// and, through it, on the total work. A bound of `usize::MAX` never exhausts
/// the entry check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RegexBudget {
    max_entries: usize,
}

impl RegexBudget {
    pub(crate) const fn unbounded() -> Self {
        Self {
            max_entries: usize::MAX,
        }
    }
    pub(crate) const fn new(max_entries: usize) -> Self {
        Self { max_entries }
    }
    fn fits(&self, entries: usize) -> bool {
        entries <= self.max_entries
    }
}

/// One node of the expression, a table entry. Children are node ids, always
/// lower than the node that names them (children are interned before their
/// parent), which keeps the resolver from recursing on depth.
#[derive(Clone, Debug)]
pub(crate) enum Node {
    /// `re.none`: the empty language.
    None,
    /// `re.all`: every word over the alphabet.
    All,
    /// `re.allchar`: every one-code-point word.
    AllChar,
    /// `str.to_re` of a concrete word: that word alone.
    ToRe(Word),
    /// `re.range` of two concrete words.
    Range(Word, Word),
    /// `re.++` (n-ary concatenation, at least two).
    Concat(Vec<u32>),
    /// `re.union` (n-ary, at least two).
    Union(Vec<u32>),
    /// `re.inter` (n-ary, at least two).
    Inter(Vec<u32>),
    /// `re.*`.
    Star(u32),
    /// `re.+`.
    Plus(u32),
    /// `re.opt`.
    Opt(u32),
    /// `re.comp`: complement over the whole alphabet.
    Comp(u32),
    /// `re.diff`.
    Diff(u32, u32),
    /// `(_ re.^ n)` for an exact, any-size `n`.
    Pow(u32, ExactInteger),
    /// `(_ re.loop n1 n2)` for exact, any-size `n1`, `n2`.
    Loop(u32, ExactInteger, ExactInteger),
}

/// The certifier's own regular expression: a node table of shared nodes.
#[derive(Clone, Debug)]
pub(crate) struct Re {
    nodes: Vec<Node>,
}

impl Re {
    /// An empty table; `intern` fills it in construction order so that every
    /// child precedes its parent.
    pub(crate) fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    /// Adds a node, returning its id. Every child must be strictly lower than
    /// the id the new node receives — a child is interned before its parent —
    /// and an n-ary constructor names two or more children, matching the
    /// standard; a violation is a typed refusal naming the condition, never
    /// an abnormal end.
    pub(crate) fn intern(&mut self, node: Node) -> Result<u32, RegexError> {
        let id = self.nodes.len() as u32;
        let check = |child: u32| {
            if child >= id {
                Err(RegexError::Invalid(RegexInvalid::ChildNotLower))
            } else {
                Ok(())
            }
        };
        match &node {
            Node::Concat(cs) | Node::Union(cs) | Node::Inter(cs) => {
                if cs.len() < 2 {
                    return Err(RegexError::Invalid(RegexInvalid::NaryTooFew));
                }
                for &child in cs {
                    check(child)?;
                }
            }
            Node::Star(c) | Node::Plus(c) | Node::Opt(c) | Node::Comp(c) => {
                check(*c)?;
            }
            Node::Diff(a, b) => {
                check(*a)?;
                check(*b)?;
            }
            _ => {}
        }
        self.nodes.push(node);
        Ok(id)
    }

    /// `re.none`.
    pub(crate) fn none(&mut self) -> Result<u32, RegexError> {
        self.intern(Node::None)
    }
    /// `re.all`.
    pub(crate) fn all(&mut self) -> Result<u32, RegexError> {
        self.intern(Node::All)
    }
    /// `re.allchar`.
    pub(crate) fn allchar(&mut self) -> Result<u32, RegexError> {
        self.intern(Node::AllChar)
    }
    /// `str.to_re` of a concrete word.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_re(&mut self, w: Word) -> Result<u32, RegexError> {
        self.intern(Node::ToRe(w))
    }
    /// `re.range` of two concrete words.
    pub(crate) fn range(&mut self, lo: Word, hi: Word) -> Result<u32, RegexError> {
        self.intern(Node::Range(lo, hi))
    }
    /// `re.++`.
    pub(crate) fn concat(&mut self, children: Vec<u32>) -> Result<u32, RegexError> {
        self.intern(Node::Concat(children))
    }
    /// `re.union`.
    pub(crate) fn union(&mut self, children: Vec<u32>) -> Result<u32, RegexError> {
        self.intern(Node::Union(children))
    }
    /// `re.inter`.
    pub(crate) fn inter(&mut self, children: Vec<u32>) -> Result<u32, RegexError> {
        self.intern(Node::Inter(children))
    }
    /// `re.*`.
    pub(crate) fn star(&mut self, c: u32) -> Result<u32, RegexError> {
        self.intern(Node::Star(c))
    }
    /// `re.+`.
    pub(crate) fn plus(&mut self, c: u32) -> Result<u32, RegexError> {
        self.intern(Node::Plus(c))
    }
    /// `re.opt`.
    pub(crate) fn opt(&mut self, c: u32) -> Result<u32, RegexError> {
        self.intern(Node::Opt(c))
    }
    /// `re.comp`.
    pub(crate) fn comp(&mut self, c: u32) -> Result<u32, RegexError> {
        self.intern(Node::Comp(c))
    }
    /// `re.diff`.
    pub(crate) fn diff(&mut self, a: u32, b: u32) -> Result<u32, RegexError> {
        self.intern(Node::Diff(a, b))
    }
    /// `(_ re.^ n)`.
    pub(crate) fn pow(&mut self, c: u32, n: ExactInteger) -> Result<u32, RegexError> {
        self.intern(Node::Pow(c, n))
    }
    /// `(_ re.loop n1 n2)`.
    pub(crate) fn loop_(
        &mut self,
        c: u32,
        n1: ExactInteger,
        n2: ExactInteger,
    ) -> Result<u32, RegexError> {
        self.intern(Node::Loop(c, n1, n2))
    }

    /// A node of the table, for the independent bounded-set self-check.
    pub(crate) fn node(&self, n: u32) -> &Node {
        &self.nodes[n as usize]
    }

    /// Whether a node has no child nodes: its membership is a constant or a
    /// direct test of the word, needing no sub-interval.
    fn is_leaf(&self, n: u32) -> bool {
        matches!(
            self.nodes[n as usize],
            Node::None | Node::All | Node::AllChar | Node::ToRe(_) | Node::Range(_, _)
        )
    }

    /// Whole-word membership of `root` in the language of the table, for the
    /// concrete `word`.
    pub(crate) fn membership(
        &self,
        root: u32,
        word: &Word,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<bool, RegexError> {
        let l = word.len();
        // The interval count (l+1)(l+2)/2 is computed with checked arithmetic
        // so an oversized word is refused before any allocation, not allowed
        // to overflow past the entry check.
        let intervals = match (l.checked_add(1), l.checked_add(2)) {
            (Some(a), Some(b)) => a.checked_mul(b).and_then(|m| m.checked_div(2)),
            _ => None,
        }
        .ok_or(RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries,
        })?;
        let nodes = self.nodes.len();
        check_stop(control)?;
        // The memo table holds one byte per (node, interval); the entry count is
        // checked before it is allocated.
        let entries = nodes.checked_mul(intervals).ok_or(RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries,
        })?;
        if !budget.fits(entries) {
            return Err(RegexError::Incomplete {
                operation: RegexOperation::Membership,
                bound: RegexBound::MemoEntries,
            });
        }
        let mut table = vec![2u8; entries];
        // The work budget bounds the frame visits and, through the
        // sub-interval reservation below, the total sub-interval lists; the
        // entry count already bounds the table, so the same bound bounds the
        // allocation of those lists (one list entry per reserved unit).
        let work_budget = budget.max_entries.saturating_mul(4).saturating_add(64);
        let mut work = 0usize;
        let mut stack: Vec<Frame> = Vec::new();
        stack.push(Frame::new(root, 0, l));
        while let Some(frame) = stack.last_mut() {
            work += 1;
            step(1);
            if work > work_budget {
                return Err(RegexError::Incomplete {
                    operation: RegexOperation::Membership,
                    bound: RegexBound::MemoEntries,
                });
            }
            check_stop(control)?;
            let idx = frame.key(&table, intervals);
            if table[idx] != 2 {
                stack.pop();
                continue;
            }
            if frame.subs.is_empty() {
                frame.subs = self.subs(frame.node, frame.i, frame.j, l);
                work += frame.subs.len();
                step(frame.subs.len());
                if work > work_budget {
                    return Err(RegexError::Incomplete {
                        operation: RegexOperation::Membership,
                        bound: RegexBound::MemoEntries,
                    });
                }
            }
            if frame.next < frame.subs.len() {
                let (c, p, q) = frame.subs[frame.next];
                frame.next += 1;
                let cidx = key(c, p, q, intervals);
                if table[cidx] == 2 {
                    if self.is_leaf(c) {
                        table[cidx] = self.leaf_value(c, p, q, word) as u8;
                        work += 1;
                    } else {
                        stack.push(Frame::new(c, p, q));
                    }
                }
            } else if self.is_leaf(frame.node) {
                table[idx] = self.leaf_value(frame.node, frame.i, frame.j, word) as u8;
                stack.pop();
            } else {
                table[idx] = self.combine(
                    frame.node, frame.i, frame.j, &table, intervals, budget, control,
                )? as u8;
                stack.pop();
            }
        }
        Ok(table[key(root, 0, l, intervals)] == 1)
    }

    /// The child sub-interval queries a membership of `(node, i, j)` depends on.
    fn subs(&self, node: u32, i: usize, j: usize, l: usize) -> Vec<(u32, usize, usize)> {
        let mut out = Vec::new();
        let _ = l;
        match &self.nodes[node as usize] {
            Node::Union(cs) | Node::Inter(cs) => {
                for &c in cs {
                    out.push((c, i, j));
                }
            }
            Node::Comp(c) | Node::Opt(c) => out.push((*c, i, j)),
            Node::Diff(a, b) => {
                out.push((*a, i, j));
                out.push((*b, i, j));
            }
            // The star/plus/power/loop and single-operand reads every sub-interval
            // of the operand; the one-interval reads are a subset of those.
            Node::Star(c) | Node::Plus(c) | Node::Pow(c, _) | Node::Loop(c, _, _) => {
                for p in i..=j {
                    for q in p..=j {
                        out.push((*c, p, q));
                    }
                }
            }
            Node::Concat(cs) => {
                for &c in cs {
                    for p in i..=j {
                        for q in p..=j {
                            out.push((c, p, q));
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }

    /// A leaf node's membership: a constant or a direct word test.
    fn leaf_value(&self, node: u32, i: usize, j: usize, word: &Word) -> bool {
        match &self.nodes[node as usize] {
            Node::None => false,
            Node::All => true,
            Node::AllChar => j - i == 1,
            Node::ToRe(w) => j - i == w.len() && word.points()[i..j] == *w.points(),
            Node::Range(a, b) => {
                if a.len() == 1 && b.len() == 1 && a.points()[0] <= b.points()[0] {
                    let (lo, hi) = (a.points()[0], b.points()[0]);
                    j - i == 1 && lo <= word.points()[i] && word.points()[i] <= hi
                } else {
                    false
                }
            }
            _ => unreachable!("leaf_value called on a non-leaf node"),
        }
    }

    /// A non-leaf node's membership once every sub-interval is in the table.
    #[allow(clippy::too_many_arguments)]
    fn combine(
        &self,
        node: u32,
        i: usize,
        j: usize,
        table: &[u8],
        intervals: usize,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<bool, RegexError> {
        match &self.nodes[node as usize] {
            Node::Union(cs) => Ok(cs.iter().any(|&c| table[key(c, i, j, intervals)] == 1)),
            Node::Inter(cs) => Ok(cs.iter().all(|&c| table[key(c, i, j, intervals)] == 1)),
            Node::Comp(c) => Ok(table[key(*c, i, j, intervals)] != 1),
            Node::Diff(a, b) => {
                Ok(table[key(*a, i, j, intervals)] == 1 && table[key(*b, i, j, intervals)] != 1)
            }
            Node::Opt(c) => Ok(i == j || table[key(*c, i, j, intervals)] == 1),
            Node::Star(c) => Ok(self.star_reach(i, j, *c, table, intervals)),
            Node::Plus(c) => {
                if i == j {
                    Ok(table[key(*c, i, i, intervals)] == 1)
                } else {
                    Ok(self.star_reach(i, j, *c, table, intervals))
                }
            }
            Node::Pow(c, n) => self.power(i, j, *c, n, table, intervals, budget, control),
            Node::Loop(c, n1, n2) => {
                if n1 > n2 {
                    return Ok(false);
                }
                self.loop_bounds(i, j, *c, n1, n2, table, intervals, budget, control)
            }
            Node::Concat(cs) => Ok(self.concat_dp(cs, i, j, table, intervals)),
            _ => unreachable!("combine called on a leaf node"),
        }
    }

    /// Boundary reachability: `word[i..j)` in `c*`. `R[q]` is reachable from `i`
    /// when some `p < q` with `R[p]` has `word[p..q)` in `c`; `R[i]` always. The
    /// empty-piece (nullable) case adds no progress and is ignored.
    fn star_reach(&self, i: usize, j: usize, c: u32, table: &[u8], intervals: usize) -> bool {
        let mut r = vec![false; j + 1];
        r[i] = true;
        for q in i + 1..=j {
            for p in i..q {
                step(1);
                if r[p] && table[key(c, p, q, intervals)] == 1 {
                    r[q] = true;
                    break;
                }
            }
        }
        r[j]
    }

    /// The split set `SPLITS(c, i, j)`: the counts `m >= 0` such that
    /// `word[i..j)` cuts into exactly `m` non-empty pieces each in `c`, as a
    /// bitset per boundary. `m = 0` only for the empty interval; `m <= j - i`.
    #[allow(clippy::too_many_arguments)]
    fn splits(
        &self,
        i: usize,
        j: usize,
        c: u32,
        table: &[u8],
        intervals: usize,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<Vec<Vec<u64>>, RegexError> {
        let width = j - i;
        let words = width.div_ceil(64) + 1;
        // The bitset allocates (width+1) * words u64s; that is checked against
        // the bound before the allocation.
        let spl_entries = (width + 1) * words;
        if !budget.fits(budget.max_entries / 4 + 64 + spl_entries) {
            return Err(RegexError::Incomplete {
                operation: RegexOperation::Splits,
                bound: RegexBound::Splits,
            });
        }
        check_stop(control)?;
        let mut counts: Vec<Vec<u64>> = vec![vec![0u64; words]; width + 1];
        counts[0][0] = 1;
        for r in 0..=width {
            check_stop(control)?;
            for s in r + 1..=width {
                step(1);
                if table[key(c, i + r, i + s, intervals)] == 1 {
                    step(2 * words);
                    let src = counts[r].clone();
                    or_shift_left(&mut counts[s], &src);
                }
            }
        }
        Ok(counts)
    }

    #[allow(clippy::too_many_arguments)]
    fn power(
        &self,
        i: usize,
        j: usize,
        c: u32,
        n: &ExactInteger,
        table: &[u8],
        intervals: usize,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<bool, RegexError> {
        let counts = self.splits(i, j, c, table, intervals, budget, control)?;
        let nullable = table[key(c, i, i, intervals)] == 1;
        for m in set_bits(&counts[j - i]) {
            let em = ExactInteger::from(m as i64);
            if em == *n || (nullable && em <= *n) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[allow(clippy::too_many_arguments)]
    fn loop_bounds(
        &self,
        i: usize,
        j: usize,
        c: u32,
        n1: &ExactInteger,
        n2: &ExactInteger,
        table: &[u8],
        intervals: usize,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<bool, RegexError> {
        let counts = self.splits(i, j, c, table, intervals, budget, control)?;
        let nullable = table[key(c, i, i, intervals)] == 1;
        for m in set_bits(&counts[j - i]) {
            let em = ExactInteger::from(m as i64);
            if em <= *n2 && (em >= *n1 || nullable) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A concatenation once every child sub-interval is in the table: a
    /// dynamic program over split points. `reach[k][q]` is true when the first
    /// `k` children match `word[i..q)`.
    fn concat_dp(&self, cs: &[u32], i: usize, j: usize, table: &[u8], intervals: usize) -> bool {
        let mut reach = vec![vec![false; j + 1]; cs.len() + 1];
        reach[0][i] = true;
        for k in 0..cs.len() {
            for q in i..=j {
                if !reach[k][q] {
                    continue;
                }
                for q2 in q..=j {
                    step(1);
                    if table[key(cs[k], q, q2, intervals)] == 1 {
                        reach[k + 1][q2] = true;
                    }
                }
            }
        }
        reach[cs.len()][j]
    }
}

/// A worklist frame: one `(node, i, j)` membership being resolved. Its
/// sub-interval queries are gathered once, then walked; the frame's depth is
/// bounded by the expression's depth but lives on the heap, so a deep
/// expression never grows the call stack.
struct Frame {
    node: u32,
    i: usize,
    j: usize,
    subs: Vec<(u32, usize, usize)>,
    next: usize,
}

impl Frame {
    fn new(node: u32, i: usize, j: usize) -> Self {
        Self {
            node,
            i,
            j,
            subs: Vec::new(),
            next: 0,
        }
    }
    fn key(&self, table: &[u8], intervals: usize) -> usize {
        let _ = table;
        key(self.node, self.i, self.j, intervals)
    }
}

/// The table index of a `(node, i, j)` interval, `0 <= i <= j <= l`.
fn key(node: u32, i: usize, j: usize, intervals: usize) -> usize {
    node as usize * intervals + j * (j + 1) / 2 + i
}

thread_local! {
    static STEPS: Cell<u64> = const { Cell::new(0) };
}

/// Counts `n` inner-loop steps.
fn step(n: usize) {
    STEPS.with(|s| s.set(s.get() + n as u64));
}

/// The steps counted since the last call, and a fresh count.
pub(crate) fn take_steps() -> u64 {
    STEPS.with(|s| s.replace(0))
}

/// Polls the control, mapping a stop to the kernel's stop outcome. A stopped
/// control is observed before any bound is checked.
fn check_stop(control: &CheckControl) -> Result<(), RegexError> {
    control.poll().map_err(RegexError::Stopped)
}

/// ORs `src` shifted left by one into `dst`, in place: the top bit of each
/// word carries into the lowest bit of the next. The sets hold one word more
/// than the largest count needs, so no carry leaves the last word.
fn or_shift_left(dst: &mut [u64], src: &[u64]) {
    let mut carry = 0;
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d |= (*s << 1) | carry;
        carry = *s >> 63;
    }
    // The top bit of the last word would shift past `dst.len()` words; there is
    // no word to carry it into, so it is dropped by the left shift as required.
}

/// Iterates the set bit indices of a little-endian bitset.
fn set_bits(bits: &[u64]) -> impl Iterator<Item = usize> + '_ {
    bits.iter().enumerate().flat_map(|(w, word)| {
        (0..64)
            .filter(move |b| *word & (1u64 << b) != 0)
            .map(move |b| w * 64 + b)
    })
}
