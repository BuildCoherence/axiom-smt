//! The cardinality lemma's search: k + 1 terms of a sort with k nullary constructors take k values
//! at most, so some two are equal. When the equalities false at level 0 hold a clique of k + 1
//! terms, the lemma over that clique is falsified there and the search refutes with no decision.

use super::*;
use crate::check_control::StopReason;
use crate::engine::ir::AtomKind;

/// The highest-degree vertices a greedy clique is grown from. On every unsat graph-colouring
/// benchmark measured, a clique larger than its colour count grew from one of the first 40.
const CLIQUE_STARTS: usize = 40;

/// The most vertices the search holds as an adjacency matrix, 8 MiB of bits.
const CLIQUE_VERTICES: usize = 8192;

/// The level-0 disequalities of one sort, after every vertex of degree below k is peeled away.
struct Graph {
    vertices: Vec<IrId>,
    /// One bit row per vertex.
    rows: Vec<u64>,
    words: usize,
}

impl Graph {
    fn adjacent(&self, vertex: usize) -> &[u64] {
        &self.rows[vertex * self.words..(vertex + 1) * self.words]
    }

    /// A clique of `size` vertices grown greedily from the highest-degree starts.
    fn clique(
        &self,
        size: usize,
        cx: &PluginCtx<'_, '_>,
    ) -> Result<Option<Vec<usize>>, StopReason> {
        let degree = |vertex: usize| {
            self.adjacent(vertex)
                .iter()
                .map(|word| word.count_ones())
                .sum::<u32>()
        };
        let mut starts: Vec<_> = (0..self.vertices.len()).collect();
        starts.sort_by_key(|&vertex| (std::cmp::Reverse(degree(vertex)), vertex));
        for &start in starts.iter().take(CLIQUE_STARTS) {
            cx.check_control().poll()?;
            let mut clique = vec![start];
            let mut candidates = self.adjacent(start).to_vec();
            while clique.len() < size && candidates.iter().any(|&word| word != 0) {
                cx.check_control().poll()?;
                let mut best = None;
                for vertex in members(&candidates) {
                    let kept: u32 = self
                        .adjacent(vertex)
                        .iter()
                        .zip(&candidates)
                        .map(|(row, candidate)| (row & candidate).count_ones())
                        .sum();
                    if best.is_none_or(|(most, _)| kept > most) {
                        best = Some((kept, vertex));
                    }
                }
                let (_, vertex) = best.expect("a candidate");
                clique.push(vertex);
                for (candidate, row) in candidates.iter_mut().zip(self.adjacent(vertex)) {
                    *candidate &= row;
                }
            }
            if clique.len() == size {
                return Ok(Some(clique));
            }
        }
        Ok(None)
    }
}

/// The set bits of `words`, ascending.
fn members(words: &[u64]) -> impl Iterator<Item = usize> + '_ {
    words.iter().enumerate().flat_map(|(index, &word)| {
        (0..64)
            .filter(move |bit| word & (1 << bit) != 0)
            .map(move |bit| index * 64 + bit)
    })
}

impl DatatypePlugin {
    /// Adds, once at level 0, the cardinality lemma over a clique of k + 1 level-0 disequal terms
    /// of each sort with k nullary constructors that has one.
    pub(super) fn cardinality_lemmas(&mut self, cx: &mut PluginCtx<'_, '_>) {
        if !self.input.cardinality || self.cardinality || cx.level() != 0 {
            return;
        }
        self.cardinality = true;
        for sort in 0..self.input.signature.sorts.len() {
            match self.cardinality_lemma(sort, cx) {
                Ok(()) => {}
                Err(reason) => {
                    self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                    return;
                }
            }
        }
    }

    fn cardinality_lemma(
        &mut self,
        sort: usize,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Result<(), StopReason> {
        let instance = &self.input.signature.sorts[sort];
        let size = instance.constructors.len() + 1;
        if !instance
            .constructors
            .iter()
            .all(|constructor| constructor.fields.is_empty())
        {
            return Ok(());
        }
        let Some((graph, pairs)) = self.disequalities(sort, size - 1, cx)? else {
            return Ok(());
        };
        let Some(clique) = graph.clique(size, cx)? else {
            return Ok(());
        };
        let members: Vec<_> = clique
            .iter()
            .map(|&vertex| graph.vertices[vertex])
            .collect();
        let mut clause = Vec::with_capacity(size * (size - 1) / 2);
        for (at, &left) in members.iter().enumerate() {
            for &right in &members[at + 1..] {
                clause.push(pairs[&(left.min(right), left.max(right))]);
            }
        }
        let key = self.remember(
            Witness {
                schema: Schema::Cardinality { sort, members },
                clause: clause.clone(),
                equalities: Vec::new(),
            },
            Vec::new(),
        );
        let guard = cx
            .global_guard()
            .expect("datatype check owns a global guard");
        cx.add_guarded_clause_with_key(Some(guard), &clause, key)
            .expect("cardinality clause belongs to the active check");
        Ok(())
    }

    /// The equalities of `sort` false at level 0 as a graph whose vertices all have `colours`
    /// neighbours or more, with the literal of each pair; `None` when fewer than `colours + 1`
    /// vertices remain, or more than the matrix bound.
    #[allow(clippy::type_complexity)]
    fn disequalities(
        &self,
        sort: usize,
        colours: usize,
        cx: &PluginCtx<'_, '_>,
    ) -> Result<Option<(Graph, FxHashMap<(IrId, IrId), Lit>)>, StopReason> {
        let target = self.input.signature.sorts[sort].sort;
        let mut pairs = FxHashMap::default();
        let mut neighbours = FxHashMap::<IrId, FxHashSet<IrId>>::default();
        for (index, atom) in self.input.atoms.iter().enumerate() {
            if index.is_multiple_of(1024) {
                cx.check_control().poll()?;
            }
            let AtomKind::Equality(left, right) = atom.kind else {
                continue;
            };
            if left == right || self.input.term(left).sort != target {
                continue;
            }
            let literal = self.literal(atom.id);
            if !cx.value(literal).is_false() {
                continue;
            }
            pairs.insert((left.min(right), left.max(right)), literal);
            neighbours.entry(left).or_default().insert(right);
            neighbours.entry(right).or_default().insert(left);
        }
        // A vertex of a clique of `colours + 1` has `colours` neighbours in it.
        let mut peel: Vec<_> = neighbours
            .iter()
            .filter(|(_, adjacent)| adjacent.len() < colours)
            .map(|(&vertex, _)| vertex)
            .collect();
        while let Some(vertex) = peel.pop() {
            let Some(adjacent) = neighbours.remove(&vertex) else {
                continue;
            };
            for other in adjacent {
                if let Some(theirs) = neighbours.get_mut(&other) {
                    theirs.remove(&vertex);
                    if theirs.len() < colours {
                        peel.push(other);
                    }
                }
            }
        }
        if neighbours.len() <= colours || neighbours.len() > CLIQUE_VERTICES {
            return Ok(None);
        }
        let mut vertices: Vec<_> = neighbours.keys().copied().collect();
        vertices.sort_unstable();
        let index: FxHashMap<_, _> = vertices
            .iter()
            .enumerate()
            .map(|(at, &vertex)| (vertex, at))
            .collect();
        let words = vertices.len().div_ceil(64);
        let mut rows = vec![0u64; vertices.len() * words];
        for (at, vertex) in vertices.iter().enumerate() {
            for other in &neighbours[vertex] {
                let column = index[other];
                rows[at * words + column / 64] |= 1 << (column % 64);
            }
        }
        Ok(Some((
            Graph {
                vertices,
                rows,
                words,
            },
            pairs,
        )))
    }
}
