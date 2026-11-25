//! Bounded boundary-tuple refinement of one language inclusion. Segment NFAs
//! retain full product coordinates and every entry-to-exit edge, including
//! cycles, so each accepting run survives in an enumerated tuple.
use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError, NfaOperation};
use crate::regular_language::{CodePoint, Interval, Nfa, NfaContents, NfaSource, NfaStateId};

use super::stab::{idx_usize, Piece};

/// A raw NFA: the frozen contents (the accessors give the states, flags, and
/// edges).
type Raw = NfaContents;

impl Raw {
    fn of(nfa: &Nfa) -> Self {
        nfa.contents().clone()
    }
}

/// One code point, checked to the theory's alphabet.
fn cp(value: u32) -> CodePoint {
    CodePoint::new(value).expect("an in-alphabet code point from a frozen label")
}

/// A state index as the `u32` the frozen contents are indexed by: the index
/// is strictly below the state count, which the budget bounds to `u32::MAX`.
fn state_u32(i: usize) -> u32 {
    u32::try_from(i).expect("a state index is below the state count, a u32")
}

/// The epsilon-free equivalent of one NFA (epsilon-removal). The language is
/// unchanged; no epsilon edge remains, so an epsilon-preserving product over
/// it carries no epsilon transitions of its own.
fn eps_free(raw: &Raw, budget: NfaBudget, control: &CheckControl) -> Result<Nfa, NfaError> {
    let n = idx_usize(raw.state_count());
    // The states are charged before the closures, whose work is quadratic in them.
    let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
    let mut id: Vec<NfaStateId> = Vec::new();
    for _ in 0..n {
        id.push(builder.add_state()?);
    }
    // Per-state epsilon closure (including the state itself).
    let mut closure: Vec<Vec<usize>> = vec![Vec::new(); n];
    for s in 0..n {
        control.poll().map_err(NfaError::Stopped)?;
        let mut stack = vec![s];
        let mut seen = vec![false; n];
        seen[s] = true;
        closure[s].push(s);
        while let Some(cur) = stack.pop() {
            control.poll().map_err(NfaError::Stopped)?;
            for &e in raw.epsilon(NfaStateId::from_index(state_u32(cur))) {
                let ei = e.as_usize();
                if !seen[ei] {
                    seen[ei] = true;
                    closure[s].push(ei);
                    stack.push(ei);
                }
            }
        }
    }
    // A state is a start iff it lies in the closure of some original start;
    // it is accepting iff some state in its closure is accepting.
    let mut starts = vec![false; n];
    for (state, reached) in closure.iter().enumerate() {
        control.poll().map_err(NfaError::Stopped)?;
        if raw.is_start(NfaStateId::from_index(state_u32(state))) {
            for &target in reached {
                starts[target] = true;
            }
        }
    }
    let accepting: Vec<bool> = (0..n)
        .map(|p| {
            closure[p]
                .iter()
                .any(|&r| raw.is_accepting(NfaStateId::from_index(state_u32(r))))
        })
        .collect();
    // The labelled edges from a state are the union over its closure,
    // de-duplicated.
    let mut labelled: Vec<Vec<(Interval, NfaStateId)>> = vec![vec![]; n];
    for p in 0..n {
        control.poll().map_err(NfaError::Stopped)?;
        let mut edges: Vec<(Interval, NfaStateId)> = Vec::new();
        for &r in &closure[p] {
            for &(interval, to) in raw.labelled(NfaStateId::from_index(state_u32(r))) {
                edges.push((interval, to));
            }
        }
        edges.sort();
        edges.dedup();
        labelled[p] = edges;
    }
    for s in 0..n {
        control.poll().map_err(NfaError::Stopped)?;
        if starts[s] {
            builder.set_start(id[s])?;
        }
        if accepting[s] {
            builder.set_accepting(id[s])?;
        }
        for &(interval, to) in &labelled[s] {
            builder.add_labelled(
                id[s],
                interval.lo().as_u32(),
                interval.hi().as_u32(),
                id[idx_usize(to.index())],
            )?;
        }
    }
    builder.freeze()
}

/// The epsilon-marked left side: each piece epsilon-free, then an epsilon
/// border from every acceptor of a piece to every start of the next. The
/// piece ranges locate each piece's states in the raw contents.
struct Marked {
    raw: Raw,
    piece_range: Vec<(u32, u32)>,
    /// Per piece, the global state indices that are the piece's own acceptors.
    piece_accept: Vec<Vec<u32>>,
}

/// Concatenates epsilon-free pieces with marked borders to preserve their boundaries.
fn marked_concat(
    pieces: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Marked, NfaError> {
    if pieces.is_empty() {
        return Ok(Marked {
            raw: Raw::of(Nfa::epsilon().nfa()),
            piece_range: Vec::new(),
            piece_accept: Vec::new(),
        });
    }
    let freed: Vec<Nfa> = pieces
        .iter()
        .map(|p| eps_free(&Raw::of(p), budget, control))
        .collect::<Result<Vec<Nfa>, NfaError>>()?;
    let counts: Vec<u32> = freed.iter().map(|p| p.contents().state_count()).collect();
    let mut piece_range: Vec<(u32, u32)> = Vec::new();
    let mut base = 0u32;
    for &c in &counts {
        base = base.checked_add(c).ok_or(NfaError::Incomplete {
            operation: NfaOperation::Intersection,
            bound: crate::engine::nfa::NfaBound::States,
        })?;
        piece_range.push((base - c, base));
    }
    let total = base;
    let id = |i: u32| NfaStateId::from_index(i);
    let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
    for _ in 0..total {
        builder.add_state()?;
    }
    let mut piece_accept: Vec<Vec<u32>> = Vec::new();
    for (i, piece) in freed.iter().enumerate() {
        let lo = piece_range[i].0;
        let cnt = counts[i];
        let c = piece.contents();
        let mut accepts = Vec::new();
        for s in 0..cnt {
            let dst = lo + s;
            if c.is_accepting(id(s)) {
                accepts.push(dst);
            }
            if c.is_start(id(s)) && i == 0 {
                builder.set_start(id(dst))?;
            }
            if c.is_accepting(id(s)) && i == pieces.len() - 1 {
                builder.set_accepting(id(dst))?;
            }
            for &e in c.epsilon(id(s)) {
                builder.add_epsilon(id(dst), id(lo + e.index()))?;
            }
            for &(iv, to) in c.labelled(id(s)) {
                builder.add_labelled(
                    id(dst),
                    iv.lo().as_u32(),
                    iv.hi().as_u32(),
                    id(lo + to.index()),
                )?;
            }
        }
        if i + 1 < pieces.len() {
            let next = piece_range[i + 1].0;
            // Every link is a charged edge: the next piece's starts are listed once.
            let next_starts: Vec<u32> = (0..counts[i + 1])
                .filter(|&t| freed[i + 1].contents().is_start(id(t)))
                .collect();
            for s in 0..cnt {
                if c.is_accepting(id(s)) {
                    for &t in &next_starts {
                        builder.add_epsilon(id(lo + s), id(next + t))?;
                    }
                }
            }
        }
        piece_accept.push(accepts);
    }
    let nfa = builder.freeze()?;
    Ok(Marked {
        raw: Raw::of(&nfa),
        piece_range,
        piece_accept,
    })
}

/// The epsilon-preserving product of the marked left side and the
/// epsilon-free right side. The product's epsilon edges are exactly the left
/// borders; the right side contributes none. State index is `left *
/// right_count + right`.
struct Product {
    raw: Raw,
    right_count: u32,
}

/// Intersects the marked left language with an epsilon-free right language, retaining border edges.
fn product(
    s: &Marked,
    t_raw: &Raw,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Product, NfaError> {
    let ns = s.raw.state_count();
    let nt = t_raw.state_count();
    let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
    if ns == 0 || nt == 0 {
        let nfa = builder.freeze()?;
        return Ok(Product {
            raw: Raw::of(&nfa),
            right_count: nt,
        });
    }
    let total = ns.checked_mul(nt).ok_or(NfaError::Incomplete {
        operation: NfaOperation::Intersection,
        bound: crate::engine::nfa::NfaBound::States,
    })?;
    let id = |i: u32| NfaStateId::from_index(i);
    let idx = |l: u32, r: u32| l * nt + r;
    for _ in 0..total {
        builder.add_state()?;
    }
    for p in 0..ns {
        control.poll().map_err(NfaError::Stopped)?;
        for q in 0..nt {
            control.poll().map_err(NfaError::Stopped)?;
            let st = idx(p, q);
            if s.raw.is_start(id(p)) && t_raw.is_start(id(q)) {
                builder.set_start(id(st))?;
            }
            if s.raw.is_accepting(id(p)) && t_raw.is_accepting(id(q)) {
                builder.set_accepting(id(st))?;
            }
            for &e in s.raw.epsilon(id(p)) {
                builder.add_epsilon(id(st), id(idx(e.index(), q)))?;
            }
            for &(i1, p1) in s.raw.labelled(id(p)) {
                for &(i2, q1) in t_raw.labelled(id(q)) {
                    if let Some(inter) = intersect_interval(&i1, &i2) {
                        builder.add_labelled(
                            id(st),
                            inter.lo().as_u32(),
                            inter.hi().as_u32(),
                            id(idx(p1.index(), q1.index())),
                        )?;
                    }
                }
            }
        }
    }
    let nfa = builder.freeze()?;
    Ok(Product {
        raw: Raw::of(&nfa),
        right_count: nt,
    })
}

/// The intersection of two alphabet intervals, if non-empty.
fn intersect_interval(a: &Interval, b: &Interval) -> Option<Interval> {
    let lo = a.lo().as_u32().max(b.lo().as_u32());
    let hi = a.hi().as_u32().min(b.hi().as_u32());
    if lo > hi {
        return None;
    }
    Interval::new(cp(lo), cp(hi))
}

/// One boundary tuple's segment languages, with full product states retained.
#[derive(Clone, Debug)]
struct Noodle {
    slices: Vec<Nfa>,
}

/// The output of a refine: one refined assignment per surviving noodle.
pub(crate) struct Refine {
    /// One entry per surviving noodle: the full updated language
    /// assignment (every variable), with the left variables refined.
    pub(crate) auts: Vec<Vec<Nfa>>,
    /// The product state count (for the caller's budget accounting).
    pub(crate) states: u64,
    pub(crate) noodles: usize,
    pub(crate) rejected: Vec<(usize, u32)>,
}

/// Refines one inclusion `lhs <= rhs` against the current language
/// assignment: builds the marked left side and the epsilon-free right side,
/// takes the product, enumerates the surviving noodles, and for each gives
/// the full updated assignment (the left variables refined by the
/// intersection of their pieces' slices, intersected with their current
/// language). A noodle with an empty left-variable slice is dropped.
pub(crate) fn refine(
    lhs: &[Piece],
    rhs: &[Piece],
    aut: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Refine, NfaError> {
    refine_using(lhs, rhs, aut, budget, control, true)
}

/// Refines through the original segment NFAs without optional determinization.
pub(crate) fn refine_original(
    lhs: &[Piece],
    rhs: &[Piece],
    aut: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Refine, NfaError> {
    refine_using(lhs, rhs, aut, budget, control, false)
}

/// Applies either language-equivalent representation to the same boundary tuples.
fn refine_using(
    lhs: &[Piece],
    rhs: &[Piece],
    aut: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
    compact: bool,
) -> Result<Refine, NfaError> {
    let lhs_nfas: Vec<Nfa> = lhs
        .iter()
        .map(|p| piece_language(p, aut))
        .collect::<Result<Vec<_>, NfaError>>()?;
    let rhs_nfas: Vec<Nfa> = rhs
        .iter()
        .map(|p| piece_language(p, aut))
        .collect::<Result<Vec<_>, NfaError>>()?;

    let s = marked_concat(&lhs_nfas, budget, control)?;
    let t_freed = eps_free(
        &Raw::of(&concat_plain(&rhs_nfas, budget, control)?),
        budget,
        control,
    )?;
    let t_raw = Raw::of(&t_freed);
    let prod = product(&s, &t_raw, budget, control)?;

    let mut noodles: Vec<Noodle> = Vec::new();
    enumerate_noodles(&prod, &s, &mut noodles, budget, control)?;

    let mut auts: Vec<Vec<Nfa>> = Vec::new();
    let mut rejected = Vec::new();
    for (ni, noodle) in noodles.iter().enumerate() {
        let updated = refine_assignment(lhs, aut, noodle, budget, control, compact)?;
        let mut empty = None;
        for (v, language) in updated.iter().enumerate() {
            if crate::engine::nfa::boolean::emptiness(language, &budget, control)?.is_none() {
                empty = Some(super::stab::idx_u32(v));
                break;
            }
        }
        if let Some(v) = empty {
            rejected.push((ni, v));
        } else {
            auts.push(updated);
        }
    }
    Ok(Refine {
        auts,
        states: u64::from(prod.raw.state_count()),
        noodles: noodles.len(),
        rejected,
    })
}

/// The language of one piece: the variable's current language, or a literal
/// NFA for a literal piece.
fn piece_language(p: &Piece, aut: &[Nfa]) -> Result<Nfa, NfaError> {
    Ok(match p {
        Piece::Var(v) => aut[idx_usize(*v)].clone(),
        Piece::Lit(w) => Nfa::literal(w).nfa().clone(),
    })
}

/// Concatenates piece languages; an empty list denotes the empty word.
fn concat_plain(nfas: &[Nfa], budget: NfaBudget, control: &CheckControl) -> Result<Nfa, NfaError> {
    use crate::engine::nfa::operations::concat;
    let mut cur: Option<Nfa> = None;
    for n in nfas {
        cur = Some(match cur {
            None => n.clone(),
            Some(c) => concat(&c, n, &budget, control)?.nfa().clone(),
        });
    }
    Ok(match cur {
        Some(c) => c,
        None => Nfa::epsilon().nfa().clone(),
    })
}

/// The full updated assignment for one noodle: every variable's language,
/// with each left variable refined by the intersection of the slices of its
/// pieces, intersected with its current language.
fn refine_assignment(
    lhs: &[Piece],
    aut: &[Nfa],
    noodle: &Noodle,
    budget: NfaBudget,
    control: &CheckControl,
    compact: bool,
) -> Result<Vec<Nfa>, NfaError> {
    use crate::engine::nfa::boolean::{determinize, intersection};
    let mut updated = aut.to_vec();
    // Variables in index order: which bound trips first does not depend on hashing.
    let mut by_var: std::collections::BTreeMap<u32, Vec<usize>> = std::collections::BTreeMap::new();
    for (pi, p) in lhs.iter().enumerate() {
        if let Piece::Var(v) = p {
            by_var.entry(*v).or_default().push(pi);
        }
    }
    for (v, pieces) in by_var {
        let mut lang = aut[idx_usize(v)].clone();
        for pi in pieces {
            let segment = if compact {
                determinize(&noodle.slices[pi], &budget, control)?
            } else {
                crate::engine::nfa::provenance::Provenanced::new(
                    noodle.slices[pi].clone(),
                    crate::engine::nfa::provenance::NfaProvenance::Leaf(
                        crate::regular_language::NfaSource::Mathematical,
                    ),
                )
            };
            lang = intersection(&lang, segment.nfa(), &budget, control)?
                .nfa()
                .clone();
        }
        updated[idx_usize(v)] = if compact {
            determinize(&lang, &budget, control)?.nfa().clone()
        } else {
            lang
        };
    }
    Ok(updated)
}

/// Enumerates reachable boundary tuples rather than paths, keeping cyclic runs in their segment languages.
fn enumerate_noodles(
    prod: &Product,
    s: &Marked,
    out: &mut Vec<Noodle>,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<(), NfaError> {
    if prod.right_count == 0 {
        return Ok(());
    }
    if s.piece_range.is_empty() {
        for state in 0..prod.raw.state_count() {
            control.poll().map_err(NfaError::Stopped)?;
            let id = NfaStateId::from_index(state);
            if prod.raw.is_start(id) && prod.raw.is_accepting(id) {
                out.push(Noodle { slices: Vec::new() });
            }
        }
        return Ok(());
    }
    let mut stack = Vec::new();
    for st in 0..prod.raw.state_count() {
        if prod.raw.is_start(NfaStateId::from_index(st)) {
            stack.push((0usize, st, Vec::<Nfa>::new()));
        }
    }
    while let Some((pi, entry, previous)) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        let last = pi + 1 == s.piece_range.len();
        let (left_lo, left_hi) = s.piece_range[pi];
        let lo = left_lo * prod.right_count;
        let hi = left_hi * prod.right_count;
        for exit in piece_endpoints(prod, s, pi, entry, lo, hi, last, control)? {
            let mut slices = previous.clone();
            slices.push(segment_language(
                prod, entry, exit, lo, hi, budget, control,
            )?);
            if last {
                out.push(Noodle { slices });
            } else {
                for &next in prod.raw.epsilon(NfaStateId::from_index(exit)) {
                    let left = next.index() / prod.right_count;
                    let (next_lo, next_hi) = s.piece_range[pi + 1];
                    if left >= next_lo && left < next_hi {
                        stack.push((pi + 1, next.index(), slices.clone()));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Finds reachable piece acceptors; only the last piece also requires right-side acceptance.
#[allow(clippy::too_many_arguments)]
fn piece_endpoints(
    prod: &Product,
    s: &Marked,
    pi: usize,
    entry: u32,
    lo: u32,
    hi: u32,
    last: bool,
    control: &CheckControl,
) -> Result<Vec<u32>, NfaError> {
    let mut seen = vec![false; idx_usize(hi - lo)];
    let mut stack = vec![entry];
    let mut out = Vec::new();
    seen[idx_usize(entry - lo)] = true;
    while let Some(state) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        let id = NfaStateId::from_index(state);
        let accepting = if last {
            prod.raw.is_accepting(id)
        } else {
            s.piece_accept[pi].contains(&(state / prod.right_count))
        };
        if accepting {
            out.push(state);
        }
        for &(_, to) in prod.raw.labelled(id) {
            let next = to.index();
            if next >= lo && next < hi && !seen[idx_usize(next - lo)] {
                seen[idx_usize(next - lo)] = true;
                stack.push(next);
            }
        }
    }
    out.sort_unstable();
    Ok(out)
}

/// Keeps every product state and edge on an entry-to-exit run, including cycles, so no segment word is dropped.
fn segment_language(
    prod: &Product,
    entry: u32,
    exit: u32,
    lo: u32,
    hi: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let n = idx_usize(hi - lo);
    let mut reachable = vec![false; n];
    let mut stack = vec![entry];
    reachable[idx_usize(entry - lo)] = true;
    let mut reverse = vec![Vec::new(); n];
    while let Some(state) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        for &(_, to) in prod.raw.labelled(NfaStateId::from_index(state)) {
            let next = to.index();
            if next >= lo && next < hi {
                reverse[idx_usize(next - lo)].push(state);
                if !reachable[idx_usize(next - lo)] {
                    reachable[idx_usize(next - lo)] = true;
                    stack.push(next);
                }
            }
        }
    }
    let mut live = vec![false; n];
    live[idx_usize(exit - lo)] = true;
    stack.push(exit);
    while let Some(state) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        for &previous in &reverse[idx_usize(state - lo)] {
            if !live[idx_usize(previous - lo)] {
                live[idx_usize(previous - lo)] = true;
                stack.push(previous);
            }
        }
    }
    let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
    let mut ids = vec![None; n];
    for (state, &keep) in live.iter().enumerate() {
        control.poll().map_err(NfaError::Stopped)?;
        if keep {
            ids[state] = Some(builder.add_state()?);
        }
    }
    let local = |state: u32| ids[idx_usize(state - lo)].expect("a retained product state");
    builder.set_start(local(entry))?;
    builder.set_accepting(local(exit))?;
    for state in lo..hi {
        control.poll().map_err(NfaError::Stopped)?;
        if !live[idx_usize(state - lo)] {
            continue;
        }
        for &(interval, to) in prod.raw.labelled(NfaStateId::from_index(state)) {
            if to.index() >= lo && to.index() < hi && live[idx_usize(to.index() - lo)] {
                builder.add_labelled(
                    local(state),
                    interval.lo().as_u32(),
                    interval.hi().as_u32(),
                    local(to.index()),
                )?;
            }
        }
    }
    builder.freeze()
}

#[cfg(test)]
#[path = "stab_product_poll_tests.rs"]
mod poll_tests;
