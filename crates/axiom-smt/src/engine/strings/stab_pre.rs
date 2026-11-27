//! The E0 cheap preprocessing (S1): pin a variable to a literal word,
//! propagate a variable forced to the empty word, and turn an equation
//! `x = y` (where one side is membership-only) into memberships on the other.
//! Each step is recorded so the witness is reconstructed and re-checked
//! against the ORIGINAL system. Also resolves a reduced-system witness back to
//! every original variable.

use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::regular_language::CodePoint;

use crate::engine::strings::stab::{
    idx_u32, idx_usize, Equation, Membership, Piece, Reduced, System, VarResolve,
};

/// The E0 cheap preprocessing. It pins a variable to a literal word,
/// propagates a variable forced to the empty word, and turns an equation
/// `x = y` (y membership-only) into memberships on x. Each step is recorded
/// so the witness is reconstructed and re-checked against the ORIGINAL
/// system. Each round polls `control`; a pin's memberships are checked
/// within `budget`.
pub(crate) fn preprocess(
    orig: &System,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Reduced, NfaError> {
    let mut live = vec![true; idx_usize(orig.nvars)];
    let mut resolve: Vec<VarResolve> = (0..orig.nvars).map(VarResolve::Live).collect();
    let mut steps: Vec<String> = Vec::new();
    let mut pins: Vec<(u32, Vec<CodePoint>)> = Vec::new();
    let mut eqs = orig.equations.clone();
    let mut mems = orig.memberships.clone();
    let mut unsat_core: Option<Vec<u32>> = None;

    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds < 128 && unsat_core.is_none() {
        control.poll().map_err(NfaError::Stopped)?;
        changed = false;
        rounds += 1;

        // --- Pin literal equations: `v = w` (or `w = v`). One pin per round:
        // find the first applicable pin, apply it, and re-scan next round.
        let pin = eqs.iter().find_map(|eq| {
            let v = literal_side_var(eq)?;
            if !live[idx_usize(v)] {
                return None;
            }
            Some((v, literal_side_word(eq)?))
        });
        if let Some((v, w)) = pin {
            if let Some(core) = pin_contradiction(v, &w, &mems, budget, control)? {
                unsat_core = Some(core);
                break;
            }
            let is_eps = w.is_empty();
            live[idx_usize(v)] = false;
            resolve[idx_usize(v)] = VarResolve::Pinned(w.clone());
            pins.push((v, w.clone()));
            if is_eps {
                steps.push(format!(
                    "epsilon propagation: variable {v} is forced to the empty word"
                ));
            } else {
                steps.push(format!("pin: variable {v} equals the literal word"));
            }
            for e in eqs.iter_mut() {
                merge_pieces(&mut e.lhs, v, &w);
                merge_pieces(&mut e.rhs, v, &w);
            }
            mems.retain(|m| m.var != v);
            changed = true;
            continue;
        }

        // --- Absorption: `v = u` (single variables) where one side is
        // membership-only.
        let uses = var_uses(&eqs, orig.nvars);
        let absorb = eqs.iter().enumerate().find_map(|(position, eq)| {
            let (v, u) = var_side(eq)?;
            if v == u {
                return None;
            }
            let only_v = uses[idx_usize(v)] == Uses::One(position);
            let only_u = uses[idx_usize(u)] == Uses::One(position);
            let (elim, keep) = match (only_v, only_u) {
                (true, true) if v < u => (v, u),
                (true, true) => (u, v),
                (true, false) => (v, u),
                (false, true) => (u, v),
                (false, false) => return None,
            };
            if !live[idx_usize(elim)] || !live[idx_usize(keep)] {
                return None;
            }
            Some((elim, keep, eq.idx))
        });
        if let Some((elim, keep, eq_idx)) = absorb {
            let moved: Vec<Membership> = mems
                .iter()
                .filter(|m| m.var == elim)
                .map(|m| Membership {
                    idx: m.idx,
                    var: keep,
                    expr: m.expr.clone(),
                    positive: m.positive,
                })
                .collect();
            mems.retain(|m| m.var != elim);
            mems.extend(moved);
            live[idx_usize(elim)] = false;
            resolve[idx_usize(elim)] = VarResolve::AliasedTo(keep);
            steps.push(format!(
                "membership absorption: variable {elim} equals variable {keep} becomes memberships"
            ));
            eqs.retain(|e| e.idx != eq_idx);
            changed = true;
            continue;
        }
    }

    // Compact the live variables. A variable that is not live occurs in no
    // equation or membership: a pin substitutes it out of every equation and
    // drops its memberships, and an absorbed variable occurs only in the
    // equation that is removed with it, its memberships moved.
    let mut compact_of = vec![0u32; live.len()];
    let mut live_count = 0u32;
    for (v, alive) in live.iter().enumerate() {
        if *alive {
            compact_of[v] = live_count;
            live_count += 1;
        }
    }
    let compact = |v: u32| -> u32 { compact_of[idx_usize(v)] };
    let reindex = |pieces: Vec<Piece>| -> Vec<Piece> {
        pieces
            .into_iter()
            .map(|p| match p {
                Piece::Var(v) => Piece::Var(compact(v)),
                Piece::Lit(w) => Piece::Lit(w),
            })
            .collect()
    };
    let new_eqs = eqs
        .into_iter()
        .map(|e| Equation {
            idx: e.idx,
            lhs: reindex(e.lhs),
            rhs: reindex(e.rhs),
        })
        .collect();
    let new_mems = mems
        .into_iter()
        .map(|m| Membership {
            idx: m.idx,
            var: compact(m.var),
            expr: m.expr,
            positive: m.positive,
        })
        .collect();
    let new_resolve = (0..orig.nvars)
        .map(|v| resolve_by_chain(v, &resolve, &compact))
        .collect();

    Ok(Reduced {
        system: System {
            nvars: live_count,
            equations: new_eqs,
            memberships: new_mems,
        },
        resolve: new_resolve,
        steps,
        pins,
        unsat_core,
    })
}

/// How many occurrences a variable has in the equations: none, exactly one
/// (in the equation at that position), or more. An absorbed `v = u` has one
/// variable per side, so a variable whose only occurrence is there is used by
/// that equation alone.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Uses {
    None,
    One(usize),
    Many,
}

/// The equations using each variable, in one pass over the system.
fn var_uses(eqs: &[Equation], nvars: u32) -> Vec<Uses> {
    let mut uses = vec![Uses::None; idx_usize(nvars)];
    for (position, e) in eqs.iter().enumerate() {
        for p in e.lhs.iter().chain(e.rhs.iter()) {
            if let Piece::Var(v) = p {
                let slot = &mut uses[idx_usize(*v)];
                *slot = match *slot {
                    Uses::None => Uses::One(position),
                    Uses::One(_) | Uses::Many => Uses::Many,
                };
            }
        }
    }
    uses
}

/// Resolves one original variable by following the alias/pin chain to a
/// pinned word or a compact live index.
/// An absorption aliases a variable only to a live one, so a chain visits
/// each variable at most once and ends within `resolve.len()` steps.
fn resolve_by_chain(v: u32, resolve: &[VarResolve], compact: &dyn Fn(u32) -> u32) -> VarResolve {
    let mut cur = v;
    for _ in 0..resolve.len() {
        match &resolve[idx_usize(cur)] {
            VarResolve::Pinned(w) => return VarResolve::Pinned(w.clone()),
            VarResolve::AliasedTo(u) => cur = *u,
            VarResolve::Live(_) => break,
        }
    }
    VarResolve::Live(compact(cur))
}

/// The membership assert index a pin word refutes, if any: a positive
/// membership the word leaves, or a negative one it enters.
/// Matching the original expression avoids constructing a complement for a fixed word.
/// A membership the budget does not settle refutes nothing here; the witness
/// re-check on the original assertions still checks it.
fn pin_contradiction(
    v: u32,
    w: &[CodePoint],
    mems: &[Membership],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<u32>>, NfaError> {
    for m in mems.iter() {
        if m.var != v {
            continue;
        }
        let holds = match super::stab_validate::membership(&m.expr, w, budget, control) {
            Ok(holds) => holds,
            Err(NfaError::Stopped(reason)) => return Err(NfaError::Stopped(reason)),
            Err(_) => continue,
        };
        if (m.positive && !holds) || (!m.positive && holds) {
            return Ok(Some(vec![m.idx]));
        }
    }
    Ok(None)
}

// --- side inspectors ------------------------------------------------------

/// The variable of a `v = w` (or `w = v`) equation, if one side is a single
/// variable and the other is a literal word (which may be the empty word).
fn literal_side_var(eq: &Equation) -> Option<u32> {
    let lhs_var = (eq.lhs.len() == 1)
        .then(|| {
            eq.lhs.first().and_then(|p| match p {
                Piece::Var(v) => Some(*v),
                _ => None,
            })
        })
        .flatten();
    let rhs_var = (eq.rhs.len() == 1)
        .then(|| {
            eq.rhs.first().and_then(|p| match p {
                Piece::Var(v) => Some(*v),
                _ => None,
            })
        })
        .flatten();
    match (lhs_var, rhs_var) {
        (Some(v), None) if eq.rhs.iter().all(|p| matches!(p, Piece::Lit(_))) => Some(v),
        (None, Some(v)) if eq.lhs.iter().all(|p| matches!(p, Piece::Lit(_))) => Some(v),
        _ => None,
    }
}

/// The word side of a `v = w` (or `w = v`) equation.
fn literal_side_word(eq: &Equation) -> Option<Vec<CodePoint>> {
    let lhs_is_var = eq.lhs.len() == 1 && matches!(eq.lhs.first()?, Piece::Var(_));
    let rhs_is_var = eq.rhs.len() == 1 && matches!(eq.rhs.first()?, Piece::Var(_));
    if lhs_is_var && !rhs_is_var {
        Some(lit_word(&eq.rhs))
    } else if rhs_is_var && !lhs_is_var {
        Some(lit_word(&eq.lhs))
    } else {
        None
    }
}

/// The word denoted by an all-literal side (empty when the side is empty).
fn lit_word(side: &[Piece]) -> Vec<CodePoint> {
    let mut out = Vec::new();
    for p in side {
        if let Piece::Lit(w) = p {
            out.extend_from_slice(w);
        }
    }
    out
}

/// The two variables of a `v = u` equation, if both sides are one variable.
fn var_side(eq: &Equation) -> Option<(u32, u32)> {
    if eq.lhs.len() != 1 || eq.rhs.len() != 1 {
        return None;
    }
    match (eq.lhs.first()?, eq.rhs.first()?) {
        (Piece::Var(v), Piece::Var(u)) => Some((*v, *u)),
        _ => None,
    }
}

/// Substitutes the pin word for a variable in a side, merging the resulting
/// adjacent literals.
fn merge_pieces(side: &mut Vec<Piece>, v: u32, w: &[CodePoint]) {
    let replaced: Vec<Piece> = side
        .iter()
        .map(|p| match p {
            Piece::Var(x) if *x == v => Piece::Lit(w.to_vec()),
            other => other.clone(),
        })
        .collect();
    let mut merged: Vec<Piece> = Vec::new();
    for p in replaced {
        match (merged.last_mut(), p) {
            (Some(Piece::Lit(acc)), Piece::Lit(mut add)) => {
                acc.append(&mut add);
            }
            (_, Piece::Lit(w)) if w.is_empty() => {}
            (_, p) => merged.push(p),
        }
    }
    *side = merged;
}

/// Resolves a reduced-system witness (compact index per live variable) to a
/// witness over every ORIGINAL variable.
pub(crate) fn resolve_witness(
    reduced: &Reduced,
    live_words: Vec<(u32, Vec<CodePoint>)>,
) -> Vec<(u32, Vec<CodePoint>)> {
    let mut by_index: Vec<Option<&[CodePoint]>> = vec![None; reduced.resolve.len()];
    for (ci, word) in &live_words {
        if let Some(slot) = by_index.get_mut(idx_usize(*ci)) {
            *slot = Some(word.as_slice());
        }
    }
    (0..idx_u32(reduced.resolve.len()))
        .map(|v| (v, resolve_alias(v, &reduced.resolve, &by_index)))
        .collect()
}

/// Follows the alias/pin chain for one original variable to its word: the
/// pinned word, the aliased variable's word, or the live variable's word
/// (`live_words` by compact index). A chain longer than the variables, or a
/// live variable without a word, resolves to the empty word, which the
/// witness re-check on the originals then judges.
fn resolve_alias(
    v: u32,
    resolve: &[VarResolve],
    live_words: &[Option<&[CodePoint]>],
) -> Vec<CodePoint> {
    let mut cur = v;
    for _ in 0..resolve.len() {
        match &resolve[idx_usize(cur)] {
            VarResolve::Pinned(w) => return w.clone(),
            VarResolve::AliasedTo(u) => cur = *u,
            VarResolve::Live(ci) => {
                return live_words
                    .get(idx_usize(*ci))
                    .copied()
                    .flatten()
                    .map(<[CodePoint]>::to_vec)
                    .unwrap_or_default();
            }
        }
    }
    Vec::new()
}

#[cfg(test)]
#[path = "stab_pre_tests.rs"]
mod tests;
