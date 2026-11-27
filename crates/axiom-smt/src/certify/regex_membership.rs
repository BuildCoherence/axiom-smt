//! Independent whole-word membership for the SMT-LIB UnicodeStrings
//! regular-language constructors, on a model's concrete word. The expression
//! is this module's own type: one constructor per RegLan constructor, sharing
//! subexpressions through a node table. Membership is decided from the
//! definition alone, with no automaton: each node reachable from the root
//! denotes a relation over the word's positions, the pairs `(p, q)` with
//! `word[p..q)` in its language, built in table order from its children's by
//! the constructor's own set operation: union, intersection, complement and
//! difference row by row, concatenation as composition, star as the
//! reflexive-transitive closure, and the counted repetitions as exact powers.
//! Nothing recurses on the expression's depth or the word's length. An upper
//! bound on the work is computed and checked against the caller's bound
//! before anything is allocated, every step is metered against it, the
//! control is polled in every loop, and a stopped control gives `Stopped`
//! while an exhausted bound gives `Incomplete` naming the operation and the
//! bound. Nothing is ever a guessed truth value, and nothing is partial.

use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;

#[path = "regex_membership_relation.rs"]
mod relation;

#[path = "regex_membership_witness.rs"]
mod witness;

use relation::{
    closure, compose, exact_sub, pieces, power, with_empty_word, Meter, Pieces, Relation,
};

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
}

/// The budget bound that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegexBound {
    /// The membership's work bound (the relations of the reachable nodes
    /// and the steps that build them) would exceed the caller's bound.
    MemoEntries,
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

/// The caller's bound on the membership's work units, the relations it
/// allocates included. A bound of `usize::MAX` never exhausts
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

/// One decided membership with what it spent: the work units, never more
/// than the bound checked before it ran, and the most relations it held at
/// once.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct MembershipRun {
    pub(crate) member: bool,
    pub(crate) work: usize,
    pub(crate) held: usize,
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

    /// The ids reachable from `root`, ascending: every child precedes its
    /// parent, so this is an evaluation order. Each node is visited once and
    /// the control is polled per node.
    fn reachable(&self, root: u32, control: &CheckControl) -> Result<Vec<u32>, RegexError> {
        let mut seen = vec![false; root as usize + 1];
        let mut stack = vec![root];
        seen[root as usize] = true;
        while let Some(n) = stack.pop() {
            check_stop(control)?;
            for c in self.children(n) {
                if !seen[c as usize] {
                    seen[c as usize] = true;
                    stack.push(c);
                }
            }
        }
        Ok((0..=root).filter(|&n| seen[n as usize]).collect())
    }

    fn children(&self, n: u32) -> Vec<u32> {
        match &self.nodes[n as usize] {
            Node::Concat(cs) | Node::Union(cs) | Node::Inter(cs) => cs.clone(),
            Node::Star(c)
            | Node::Plus(c)
            | Node::Opt(c)
            | Node::Comp(c)
            | Node::Pow(c, _)
            | Node::Loop(c, _, _) => vec![*c],
            Node::Diff(a, b) => vec![*a, *b],
            Node::None | Node::All | Node::AllChar | Node::ToRe(_) | Node::Range(_, _) => {
                Vec::new()
            }
        }
    }

    /// The work units the relation of node `n` costs at most over a word of
    /// `l` letters: one unit per relation word read or written and per
    /// letter compared, and eight per relation word allocated, one per byte.
    /// `None` where the count overflows.
    fn node_work(&self, n: u32, l: usize) -> Option<usize> {
        let rows = l.checked_add(1)?;
        let words = rows.div_ceil(64);
        let m = rows.checked_mul(words)?;
        let alloc = m.checked_mul(8)?;
        let sum = |parts: &[usize]| parts.iter().try_fold(0usize, |t, &p| t.checked_add(p));
        // One composition: a fresh relation, and per row a scan of the left
        // row and one row union per bit set in it.
        let compose = sum(&[alloc, m, rows.checked_mul(m)?])?;
        let squarings = (usize::BITS - rows.leading_zeros()) as usize;
        match &self.nodes[n as usize] {
            Node::None => Some(alloc),
            Node::All | Node::Comp(_) => sum(&[alloc, m]),
            Node::AllChar | Node::Range(_, _) => sum(&[alloc, rows]),
            Node::ToRe(w) => sum(&[alloc, rows.checked_mul(w.len().checked_add(1)?)?]),
            Node::Union(cs) | Node::Inter(cs) => sum(&[alloc, m.checked_mul(cs.len())?]),
            Node::Opt(_) => sum(&[alloc, m, rows]),
            Node::Diff(_, _) => sum(&[alloc, m, m]),
            Node::Star(_) | Node::Plus(_) => sum(&[
                alloc,
                rows.checked_mul(words.checked_add(2)?)?,
                rows.checked_mul(m)?,
                rows,
            ]),
            Node::Concat(cs) => (cs.len() - 1).checked_mul(compose),
            // Two powers by squaring, each at most two compositions per bit
            // of the count, a fresh optional piece and one composition more.
            Node::Pow(_, _) | Node::Loop(_, _, _) => sum(&[
                alloc.checked_mul(5)?,
                m.checked_mul(3)?,
                rows.checked_mul(3)?,
                squarings
                    .checked_mul(4)?
                    .checked_add(1)?
                    .checked_mul(compose)?,
            ]),
        }
    }

    /// An upper bound on the work units of `membership(root, word)` for a
    /// word of `l` letters: the sum of the reachable nodes' bounds.
    pub(crate) fn membership_work(
        &self,
        root: u32,
        l: usize,
        control: &CheckControl,
    ) -> Result<usize, RegexError> {
        let exhausted = RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries,
        };
        let mut total: usize = 0;
        for n in self.reachable(root, control)? {
            let work = self.node_work(n, l).ok_or(exhausted)?;
            total = total.checked_add(work).ok_or(exhausted)?;
        }
        Ok(total)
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
        self.membership_with_work(root, word, budget, control)
            .map(|run| run.member)
    }

    /// Whole-word membership and the work units it spent, never more than
    /// `membership_work`: the bound is checked against the budget before
    /// anything is allocated, and every step is metered against it.
    pub(crate) fn membership_with_work(
        &self,
        root: u32,
        word: &Word,
        budget: &RegexBudget,
        control: &CheckControl,
    ) -> Result<MembershipRun, RegexError> {
        check_stop(control)?;
        let l = word.len();
        let bound = self.membership_work(root, l, control)?;
        if !budget.fits(bound) {
            return Err(RegexError::Incomplete {
                operation: RegexOperation::Membership,
                bound: RegexBound::MemoEntries,
            });
        }
        let mut meter = Meter { left: bound };
        let order = self.reachable(root, control)?;
        // The parents not yet built, per node: a relation is dropped once its
        // last parent is built, so only the frontier is held.
        let mut parents = vec![0usize; root as usize + 1];
        for &n in &order {
            for c in self.children(n) {
                parents[c as usize] += 1;
            }
        }
        let mut relations: Vec<Option<Relation>> = vec![None; root as usize + 1];
        let (mut live, mut held) = (0, 0);
        for &n in &order {
            let relation = self.relation(n, word, &relations, &mut meter, control)?;
            relations[n as usize] = Some(relation);
            live += 1;
            held = held.max(live);
            for c in self.children(n) {
                parents[c as usize] -= 1;
                if parents[c as usize] == 0 {
                    relations[c as usize] = None;
                    live -= 1;
                }
            }
        }
        let root_relation = relations[root as usize]
            .as_ref()
            .expect("the root is reachable");
        Ok(MembershipRun {
            member: root_relation.get(0, l),
            work: bound - meter.left,
            held,
        })
    }

    /// The relation of node `n` over the word, once its children's are built.
    fn relation(
        &self,
        n: u32,
        word: &Word,
        built: &[Option<Relation>],
        meter: &mut Meter,
        control: &CheckControl,
    ) -> Result<Relation, RegexError> {
        let rows = word.len() + 1;
        let of = |c: &u32| {
            built[*c as usize]
                .as_ref()
                .expect("children precede their parent")
        };
        let out = match &self.nodes[n as usize] {
            Node::None => Relation::empty(rows, meter)?,
            Node::All => {
                let mut out = Relation::empty(rows, meter)?;
                for p in 0..rows {
                    check_stop(control)?;
                    meter.charge(out.words)?;
                    for k in 0..out.words {
                        out.bits[p * out.words + k] = out.upper(p, k);
                    }
                }
                out
            }
            Node::AllChar | Node::Range(_, _) => {
                let mut out = Relation::empty(rows, meter)?;
                meter.charge(rows)?;
                for p in 0..word.len() {
                    if self.letter_matches(n, word.points()[p]) {
                        out.set(p, p + 1);
                    }
                }
                out
            }
            Node::ToRe(w) => {
                let mut out = Relation::empty(rows, meter)?;
                for p in 0..rows {
                    check_stop(control)?;
                    meter.charge(w.len() + 1)?;
                    if word.points()[p..].starts_with(w.points()) {
                        out.set(p, p + w.len());
                    }
                }
                out
            }
            Node::Union(cs) | Node::Inter(cs) => {
                let union = matches!(self.nodes[n as usize], Node::Union(_));
                let mut out = Relation::copy_of(of(&cs[0]), meter)?;
                for c in &cs[1..] {
                    check_stop(control)?;
                    meter.charge(out.bits.len())?;
                    for (o, x) in out.bits.iter_mut().zip(&of(c).bits) {
                        if union {
                            *o |= *x;
                        } else {
                            *o &= *x;
                        }
                    }
                }
                out
            }
            Node::Comp(c) => {
                let mut out = Relation::empty(rows, meter)?;
                for p in 0..rows {
                    check_stop(control)?;
                    meter.charge(out.words)?;
                    for k in 0..out.words {
                        let at = p * out.words + k;
                        out.bits[at] = !of(c).bits[at] & out.upper(p, k);
                    }
                }
                out
            }
            Node::Opt(c) => with_empty_word(of(c), meter)?,
            Node::Diff(a, b) => {
                let mut out = Relation::copy_of(of(a), meter)?;
                meter.charge(out.bits.len())?;
                for (o, x) in out.bits.iter_mut().zip(&of(b).bits) {
                    *o &= !*x;
                }
                out
            }
            Node::Star(c) => closure(of(c), meter, control)?,
            Node::Plus(c) => {
                // A non-empty word is in `c+` exactly when it is in `c*`;
                // the empty word exactly when it is in `c`.
                let mut out = closure(of(c), meter, control)?;
                meter.charge(rows)?;
                for p in 0..rows {
                    if !of(c).get(p, p) {
                        out.clear(p, p);
                    }
                }
                out
            }
            Node::Concat(cs) => {
                let mut out = compose(of(&cs[0]), of(&cs[1]), meter, control)?;
                for c in &cs[2..] {
                    out = compose(&out, of(c), meter, control)?;
                }
                out
            }
            Node::Pow(c, k) => {
                // `k` pieces, each a non-empty piece of `c` or, when `c`
                // accepts the empty word, padding: the power of the relation,
                // which stops growing past `l` non-empty pieces.
                let base = of(c);
                match pieces(k, word.len()) {
                    Pieces::Within(e) => power(base, e, meter, control)?,
                    Pieces::Beyond if base.get(0, 0) => power(base, word.len(), meter, control)?,
                    Pieces::Negative | Pieces::Beyond => Relation::empty(rows, meter)?,
                }
            }
            Node::Loop(c, lo, hi) => {
                self.loop_relation(of(c), lo, hi, word.len(), meter, control)?
            }
        };
        Ok(out)
    }

    /// Between `lo` and `hi` pieces of `base`: `base^lo` then up to
    /// `hi - lo` more, each a piece or nothing. A nullable `base` pads any
    /// count up to `hi`, so only `hi` binds.
    fn loop_relation(
        &self,
        base: &Relation,
        lo: &ExactInteger,
        hi: &ExactInteger,
        l: usize,
        meter: &mut Meter,
        control: &CheckControl,
    ) -> Result<Relation, RegexError> {
        let up_to = match pieces(hi, l) {
            Pieces::Negative => None,
            Pieces::Within(e) => Some(e),
            Pieces::Beyond => Some(l),
        };
        let low = match pieces(lo, l) {
            Pieces::Negative => Some(0),
            Pieces::Within(e) => Some(e),
            Pieces::Beyond => None,
        };
        match (up_to, low) {
            (Some(_), _) if lo > hi => Relation::empty(base.rows, meter),
            (Some(up_to), _) if base.get(0, 0) => power(base, up_to, meter, control),
            (Some(_), Some(low)) => {
                let optional = with_empty_word(base, meter)?;
                let extra = exact_sub(hi, lo).min(l);
                let head = power(base, low, meter, control)?;
                let tail = power(&optional, extra, meter, control)?;
                compose(&head, &tail, meter, control)
            }
            _ => Relation::empty(base.rows, meter),
        }
    }

    /// Whether one letter is in a one-letter node's language.
    fn letter_matches(&self, n: u32, letter: u32) -> bool {
        match &self.nodes[n as usize] {
            Node::AllChar => true,
            Node::Range(a, b) => {
                a.len() == 1
                    && b.len() == 1
                    && a.points()[0] <= b.points()[0]
                    && a.points()[0] <= letter
                    && letter <= b.points()[0]
            }
            _ => unreachable!("letter_matches called on a node that is not one letter"),
        }
    }
}

/// Polls the control, mapping a stop to the kernel's stop outcome. A stopped
/// control is observed before any bound is checked.
fn check_stop(control: &CheckControl) -> Result<(), RegexError> {
    control.poll().map_err(RegexError::Stopped)
}
