//! The inclusion graph of a word-equation system and its chain-free
//! (acyclic) test. Each non-tautology equation `lhs = rhs` contributes two
//! directed inclusions, one per direction. The system is chain-free when
//! both the variable dependency graph (an edge from each left-side variable
//! to each right-side variable, including self-edges) and the inclusion
//! node graph (an edge from an inclusion to another when the first's left
//! side shares a variable occurrence with the second's right side, the two
//! directions of one equation sharing an occurrence giving no edge) are
//! acyclic. The decision procedure processes the inclusions in a
//! topological order of the node graph.

use super::stab::{idx_usize, Equation, Piece, System};
use crate::check_control::CheckControl;
use crate::engine::nfa::NfaError;

/// One inclusion node: one direction of one equation. `dir 0` is
/// `lhs <= rhs`, `dir 1` is `rhs <= lhs`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InclusionNode {
    /// The equation index (into `System::equations`).
    pub(crate) eq_id: usize,
    /// 0 for `lhs <= rhs`, 1 for `rhs <= lhs`.
    pub(crate) dir: u8,
}

impl InclusionNode {
    /// The left and right sides of this node, as pieces.
    pub(crate) fn sides<'a>(&self, system: &'a System) -> (&'a [Piece], &'a [Piece]) {
        let eq: &'a Equation = &system.equations[self.eq_id];
        if self.dir == 0 {
            (&eq.lhs, &eq.rhs)
        } else {
            (&eq.rhs, &eq.lhs)
        }
    }
}

/// Whether an equation is a tautology: its two sides are identical piece
/// sequences (it is trivially satisfied and contributes no inclusion).
pub(crate) fn is_tautology(eq: &Equation) -> bool {
    eq.lhs.len() == eq.rhs.len() && eq.lhs.iter().zip(&eq.rhs).all(|(a, b)| a == b)
}

/// The inclusion nodes: both directions of every non-tautology equation.
pub(crate) fn inclusion_nodes(system: &System) -> Vec<InclusionNode> {
    let mut nodes = Vec::new();
    for (i, eq) in system.equations.iter().enumerate() {
        if is_tautology(eq) {
            continue;
        }
        nodes.push(InclusionNode { eq_id: i, dir: 0 });
        nodes.push(InclusionNode { eq_id: i, dir: 1 });
    }
    nodes
}

/// The variable dependency edges: for each equation, an edge from each
/// left-side variable to each right-side variable (self-edges included).
fn var_edges(system: &System, control: &CheckControl) -> Result<Vec<(u32, u32)>, NfaError> {
    let mut edges = Vec::new();
    for eq in &system.equations {
        control.poll().map_err(NfaError::Stopped)?;
        let left: Vec<u32> = eq
            .lhs
            .iter()
            .filter_map(|p| match p {
                Piece::Var(v) => Some(*v),
                Piece::Lit(_) => None,
            })
            .collect();
        let right: Vec<u32> = eq
            .rhs
            .iter()
            .filter_map(|p| match p {
                Piece::Var(v) => Some(*v),
                Piece::Lit(_) => None,
            })
            .collect();
        for x in &left {
            for y in &right {
                edges.push((*x, *y));
            }
        }
    }
    Ok(edges)
}

/// An occurrence of a variable on a side of an equation: the equation index,
/// the side (0 = lhs, 1 = rhs), and the piece position.
type Occurrence = (usize, u8, usize);

/// The inclusion node edges: node `i` -> node `j` when node `i`'s left side
/// and node `j`'s right side share a variable occurrence, and the two
/// occurrences differ (the two directions of one equation sharing a
/// variable on the same side give no edge unless that variable occurs twice
/// there).
pub(crate) fn node_edges(
    system: &System,
    nodes: &[InclusionNode],
    control: &CheckControl,
) -> Result<Vec<Vec<usize>>, NfaError> {
    dependency_edges(system, nodes, false, control)
}

/// Finds all inclusions affected by refinement, including the opposite direction's same occurrence.
pub(crate) fn invalidation_edges(
    system: &System,
    nodes: &[InclusionNode],
    control: &CheckControl,
) -> Result<Vec<Vec<usize>>, NfaError> {
    dependency_edges(system, nodes, true, control)
}

/// Builds inclusion dependencies, optionally retaining same-occurrence edges for worklist invalidation.
fn dependency_edges(
    system: &System,
    nodes: &[InclusionNode],
    same_occurrence: bool,
    control: &CheckControl,
) -> Result<Vec<Vec<usize>>, NfaError> {
    // Left and right occurrence sets of each node.
    let mut left_occ: Vec<Vec<(u32, Occurrence)>> = Vec::new();
    let mut right_occ: Vec<Vec<(u32, Occurrence)>> = Vec::new();
    for node in nodes {
        let (lhs, rhs) = node.sides(system);
        let side = if node.dir == 0 { 0u8 } else { 1 };
        let other = if node.dir == 0 { 1u8 } else { 0 };
        let lo: Vec<(u32, Occurrence)> = lhs
            .iter()
            .enumerate()
            .filter_map(|(pos, p)| match p {
                Piece::Var(v) => Some((*v, (node.eq_id, side, pos))),
                Piece::Lit(_) => None,
            })
            .collect();
        let ro: Vec<(u32, Occurrence)> = rhs
            .iter()
            .enumerate()
            .filter_map(|(pos, p)| match p {
                Piece::Var(v) => Some((*v, (node.eq_id, other, pos))),
                Piece::Lit(_) => None,
            })
            .collect();
        left_occ.push(lo);
        right_occ.push(ro);
    }
    let mut edges: Vec<Vec<usize>> = vec![vec![]; nodes.len()];
    for (i, left) in left_occ.iter().enumerate() {
        control.poll().map_err(NfaError::Stopped)?;
        for (j, right) in right_occ.iter().enumerate() {
            if i == j {
                continue;
            }
            let mut found = false;
            for &(vi, oi) in left {
                for &(vj, oj) in right {
                    if vi == vj && (same_occurrence || oi != oj) {
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
            }
            if found {
                edges[i].push(j);
            }
        }
    }
    Ok(edges)
}

/// Whether the system is chain-free: both the variable dependency graph and
/// the inclusion node graph are acyclic.
pub(crate) fn is_chain_free(system: &System, control: &CheckControl) -> Result<bool, NfaError> {
    let nodes = inclusion_nodes(system);
    let nedges = node_edges(system, &nodes, control)?;
    if !acyclic(&nodes, &nedges) {
        return Ok(false);
    }
    // The variable dependency graph: nodes are the variables that occur on
    // some side; the edges are the left-to-right pairs.
    let nvars = idx_usize(system.nvars);
    let mut vadj: Vec<Vec<u32>> = vec![vec![]; nvars];
    for (x, y) in var_edges(system, control)? {
        vadj[idx_usize(x)].push(y);
    }
    Ok(acyclic_vars(&vadj))
}

/// A topological order of the inclusion node graph, if it is a DAG. The
/// order is such that every edge points forward, so a refined node's
/// dependents all come after it.
pub(crate) fn topo_order(
    system: &System,
    nodes: &[InclusionNode],
    control: &CheckControl,
) -> Result<Option<Vec<usize>>, NfaError> {
    let edges = node_edges(system, nodes, control)?;
    if !acyclic(nodes, &edges) {
        return Ok(None);
    }
    let n = nodes.len();
    let mut indeg = vec![0usize; n];
    for e in &edges {
        for &j in e {
            indeg[j] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut order = Vec::new();
    while let Some(v) = queue.pop() {
        order.push(v);
        for &j in &edges[v] {
            indeg[j] -= 1;
            if indeg[j] == 0 {
                queue.push(j);
            }
        }
    }
    Ok((order.len() == n).then_some(order))
}

/// Whether a node graph (given its edges) is acyclic (Kahn's algorithm).
fn acyclic(nodes: &[InclusionNode], edges: &[Vec<usize>]) -> bool {
    let _ = nodes;
    let n = edges.len();
    if n == 0 {
        return true;
    }
    let mut indeg = vec![0usize; n];
    for e in edges {
        for &j in e {
            indeg[j] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut seen = 0usize;
    while let Some(v) = queue.pop() {
        seen += 1;
        for &j in &edges[v] {
            indeg[j] -= 1;
            if indeg[j] == 0 {
                queue.push(j);
            }
        }
    }
    seen == n
}

/// Whether a variable adjacency graph is acyclic (Kahn's algorithm).
fn acyclic_vars(adj: &[Vec<u32>]) -> bool {
    let n = adj.len();
    if n == 0 {
        return true;
    }
    let mut indeg = vec![0usize; n];
    for e in adj {
        for &y in e {
            indeg[idx_usize(y)] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut seen = 0usize;
    while let Some(v) = queue.pop() {
        seen += 1;
        for &y in &adj[v] {
            indeg[idx_usize(y)] -= 1;
            if indeg[idx_usize(y)] == 0 {
                queue.push(idx_usize(y));
            }
        }
    }
    seen == n
}
