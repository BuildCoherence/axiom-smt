//! TabuCol (Hertz and de Werra) restricted to the allowed colours of each
//! vertex. Only a conflict-free assignment supplies decision hints.

use super::{CheckControl, Graph, StopReason};

// Bound the two tables, the scans over candidate moves and the cost of
// updating neighbours. Large graphs stay with the ordinary SAT search.
const MAX_CELLS: usize = 1 << 16;
const MAX_WORK: usize = 1 << 26;
const STALLED_SWEEPS: usize = 8;

impl Graph {
    pub(super) fn recolour(
        &self,
        control: &CheckControl,
    ) -> Result<Option<Vec<(usize, usize)>>, StopReason> {
        let n = self.vertices.len();
        let k = self.constructors;
        let cells = n.saturating_mul(k);
        if cells == 0 || cells > MAX_CELLS {
            return Ok(None);
        }
        let mut degree = 0;
        let mut edges = 0usize;
        for adjacent in &self.neighbours {
            control.poll()?;
            degree = degree.max(adjacent.len());
            edges = edges.saturating_add(adjacent.len());
        }
        if edges > MAX_WORK / 8 || degree > MAX_CELLS {
            return Ok(None);
        }
        let moves = MAX_WORK / (cells + degree);
        let allowed = |v: usize, c: usize| self.allowed[v].as_ref().is_none_or(|list| list[c]);
        // Stable xorshift tie breaking keeps repeated runs reproducible.
        let mut state = 1u64;
        let mut choose = |limit: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as usize % limit
        };
        let mut colour = Vec::with_capacity(n);
        // counts[v*k+c] is the number of incident edges to colour c.
        let mut counts = vec![0usize; cells];
        let mut conflicts = 0;
        for v in 0..n {
            control.poll()?;
            let Some(c) = (0..k)
                .filter(|&c| allowed(v, c))
                .min_by_key(|&c| (counts[v * k + c], choose(4096)))
            else {
                return Ok(None);
            };
            conflicts += counts[v * k + c];
            colour.push(c);
            for &u in &self.neighbours[v] {
                counts[u * k + c] += 1;
            }
        }
        let mut best = conflicts;
        let mut improved = 0;
        let mut tabu = vec![0usize; cells];
        for step in 1..=moves {
            control.poll()?;
            if conflicts == 0 || step - improved > STALLED_SWEEPS * n {
                break;
            }
            let (mut score, mut ties) = (usize::MAX, 0);
            let mut selected = None;
            for (v, &old) in colour.iter().enumerate() {
                let removed = counts[v * k + old];
                if removed == 0 {
                    continue;
                }
                for c in 0..k {
                    if c == old || !allowed(v, c) {
                        continue;
                    }
                    let next = conflicts - removed + counts[v * k + c];
                    // Allow an early return to a colour only for a new best.
                    if next > score || (tabu[v * k + c] > step && next >= best) {
                        continue;
                    }
                    if next < score {
                        score = next;
                        ties = 0;
                    }
                    ties += 1;
                    if ties == 1 || choose(ties) == 0 {
                        selected = Some((v, c));
                    }
                }
            }
            let Some((v, new)) = selected else { continue };
            let old = colour[v];
            tabu[v * k + old] = step + 1 + choose(10) + 3 * conflicts / 5;
            for &u in &self.neighbours[v] {
                counts[u * k + old] -= 1;
                counts[u * k + new] += 1;
            }
            colour[v] = new;
            conflicts = score;
            if conflicts < best {
                best = conflicts;
                improved = step;
            }
        }
        Ok((conflicts == 0).then(|| colour.into_iter().enumerate().collect()))
    }
}
