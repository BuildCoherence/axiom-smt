//! Bounded worklist stabilization with named contradictions for closed branches.
//! Language refinement requeues affected inclusions; canonical shortest words
//! supply candidate witnesses that the caller checks against the original system.
use std::collections::VecDeque;

use crate::check_control::CheckControl;
use crate::engine::nfa::boolean::{determinize, emptiness};
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::regular_language::{CodePoint, Nfa};

use crate::engine::strings::stab::{idx_usize, BranchClosure, Piece, System, Witness};
use crate::engine::strings::stab_graph::{invalidation_edges, InclusionNode};
use crate::engine::strings::stab_product::{refine, refine_original, Refine};

pub(crate) enum IndependentFailure {
    Empty(u32, super::stab_cert::Checked),
    Certificate(super::stab_cert::Failure),
}

pub(super) type IndependentResult = Result<Result<Witness, IndependentFailure>, NfaError>;

/// Finds one word in each independent membership conjunction without constructing complements.
/// An empty search names the variable whose membership language is empty.
pub(crate) fn build_independent_witness(
    system: &System,
    budget: NfaBudget,
    control: &CheckControl,
) -> IndependentResult {
    let mut out = Vec::new();
    for v in 0..system.nvars {
        use super::stab_lazy::{checked_membership_word, MembershipDecision};
        let word = checked_membership_word(system, v, budget, control)?;
        match word {
            MembershipDecision::Word(w) => out.push((v, w)),
            MembershipDecision::Empty(checked) => {
                return Ok(Err(IndependentFailure::Empty(v, checked)))
            }
            MembershipDecision::Refused(reason) => {
                return Ok(Err(IndependentFailure::Certificate(reason)))
            }
        }
    }
    Ok(Ok(out))
}

/// The initial language of one variable: its positive memberships
/// intersected, its negative memberships subtracted. No memberships is the
/// universal language.
pub(crate) fn initial_language(
    system: &System,
    v: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    super::stab_lazy::membership_language(system, v, budget, control)
}

/// Re-checks a full witness against the ORIGINAL system: every equation's two
/// sides are the same word, and every membership holds. The check shares no
/// residual normalization with the solver; it is the authority for a SAT answer.
pub(crate) fn recheck_witness(
    orig: &System,
    full: &[(u32, Vec<CodePoint>)],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    let mut by_var: Vec<Option<&[CodePoint]>> = vec![None; idx_usize(orig.nvars)];
    for (x, w) in full {
        if let Some(slot) = by_var.get_mut(idx_usize(*x)) {
            *slot = Some(w.as_slice());
        }
    }
    let words: Vec<&[CodePoint]> = by_var.into_iter().map(Option::unwrap_or_default).collect();
    for eq in &orig.equations {
        control.poll().map_err(NfaError::Stopped)?;
        if concat_pieces(&eq.lhs, &words) != concat_pieces(&eq.rhs, &words) {
            return Ok(false);
        }
    }
    for m in &orig.memberships {
        let w = words[idx_usize(m.var)];
        let holds = super::stab_validate::membership(&m.expr, w, budget, control)?;
        if holds != m.positive {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The word denoted by a concatenation of pieces under a witness.
fn concat_pieces(pieces: &[Piece], words: &[&[CodePoint]]) -> Vec<CodePoint> {
    let mut out = Vec::new();
    for p in pieces {
        match p {
            Piece::Var(v) => out.extend_from_slice(words[idx_usize(*v)]),
            Piece::Lit(w) => out.extend_from_slice(w),
        }
    }
    out
}

/// Tries an equivalent bounded construction only after a construction bound; stops and invalid errors propagate.
fn after_budget<T>(
    first: Result<T, NfaError>,
    alternative: impl FnOnce() -> Result<T, NfaError>,
) -> Result<T, NfaError> {
    match first {
        Err(NfaError::Incomplete { .. }) => alternative(),
        other => other,
    }
}

type Branch = (Vec<Nfa>, Vec<usize>);
type SearchResult = (Option<Witness>, Vec<BranchClosure>, u64);

/// Tries direct refinement before compact refinement after a construction bound.
/// Both representations use lazy inclusion checks.
pub(crate) fn branch_search(
    system: &System,
    nodes: &[InclusionNode],
    order: &[usize],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<SearchResult, NfaError> {
    after_budget(
        branch_search_inclusion(system, nodes, order, budget, control, false, true),
        || branch_search_inclusion(system, nodes, order, budget, control, true, true),
    )
}

/// Compares explicit and lazy inclusion while retaining the requested refinement representation.
fn branch_search_using(
    system: &System,
    nodes: &[InclusionNode],
    order: &[usize],
    budget: NfaBudget,
    control: &CheckControl,
    compact: bool,
) -> Result<SearchResult, NfaError> {
    branch_search_inclusion(system, nodes, order, budget, control, compact, compact)
}

/// Initializes exact membership languages for one refinement representation.
fn branch_search_inclusion(
    system: &System,
    nodes: &[InclusionNode],
    order: &[usize],
    budget: NfaBudget,
    control: &CheckControl,
    compact: bool,
    lazy_inclusion: bool,
) -> Result<SearchResult, NfaError> {
    let initial: Vec<Nfa> = (0..system.nvars)
        .map(|v| initial_language(system, v, budget, control))
        .collect::<Result<Vec<_>, NfaError>>()?;
    search_queue_using(
        system,
        nodes,
        VecDeque::from([(initial, order.to_vec())]),
        budget,
        control,
        compact,
        lazy_inclusion,
    )
}

/// Refines queued assignments until a stable witness appears or every branch has a named contradiction.
fn search_queue(
    system: &System,
    nodes: &[InclusionNode],
    queue: VecDeque<Branch>,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<SearchResult, NfaError> {
    search_queue_using(system, nodes, queue, budget, control, true, true)
}

/// Searches one fixed representation without interpreting construction bounds as contradictions.
fn search_queue_using(
    system: &System,
    nodes: &[InclusionNode],
    mut queue: VecDeque<Branch>,
    budget: NfaBudget,
    control: &CheckControl,
    compact: bool,
    lazy_inclusion: bool,
) -> Result<SearchResult, NfaError> {
    let deps = invalidation_edges(system, nodes, control)?;
    let mut closures = Vec::new();
    let mut tree = 0u64;
    let mut search_meter =
        NfaBuilder::with_budget(budget, crate::regular_language::NfaSource::Mathematical);
    let tick = search_meter.add_state()?;
    loop {
        control.poll().map_err(NfaError::Stopped)?;
        search_meter.set_start(tick)?;
        let Some((aut, wl)) = queue.pop_front() else {
            return Ok((None, closures, tree));
        };
        if wl.is_empty() {
            tree += 1;
            match stable_witness(&aut, budget, control)? {
                Ok(witness) => return Ok((Some(witness), closures, tree)),
                Err(variable) => {
                    closures.push(BranchClosure::EmptyVariable { variable });
                    continue;
                }
            }
        }
        let mut rest = wl;
        let v = rest.remove(0);
        let node = &nodes[v];
        let (lhs, rhs) = node.sides(system);
        let lhs_nfa = concat_current(lhs, &aut, budget, control)?;
        let rhs_nfa = concat_current(rhs, &aut, budget, control)?;
        let contained = if lazy_inclusion {
            included(&lhs_nfa, &rhs_nfa, budget, control)?
        } else {
            use crate::engine::nfa::boolean::difference;
            let difference = difference(&lhs_nfa, &rhs_nfa, &budget, control)?;
            emptiness(difference.nfa(), &budget, control)?.is_none()
        };
        if contained {
            queue.push_back((aut, rest));
            continue;
        }
        let Refine {
            auts,
            noodles,
            rejected,
            ..
        } = if compact {
            refine(lhs, rhs, &aut, budget, control)?
        } else {
            refine_original(lhs, rhs, &aut, budget, control)?
        };
        let assertion = system.equations[node.eq_id].idx;
        for (noodle, variable) in rejected {
            tree += 1;
            closures.push(BranchClosure::EmptyNoodleVariable {
                assertion,
                direction: node.dir,
                noodle,
                variable,
            });
        }
        if noodles == 0 {
            tree += 1;
            closures.push(BranchClosure::EmptyProduct {
                assertion,
                direction: node.dir,
            });
            continue;
        }
        let mut next = rest;
        for &d in &deps[v] {
            if !next.contains(&d) {
                next.push(d);
            }
        }
        for new_aut in auts {
            tree += 1;
            queue.push_back((new_aut, next.clone()));
        }
    }
}

/// Selects shortest lexicographic words after determinization, independent of NFA numbering.
fn stable_witness(
    aut: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Result<Witness, u32>, NfaError> {
    let mut witness = Vec::new();
    for (v, nfa) in aut.iter().enumerate() {
        let canonical = determinize(nfa, &budget, control)?;
        match emptiness(canonical.nfa(), &budget, control)? {
            Some(w) => witness.push((crate::engine::strings::stab::idx_u32(v), w)),
            None => return Ok(Err(crate::engine::strings::stab::idx_u32(v))),
        }
    }
    Ok(Ok(witness))
}

#[test]
fn an_empty_terminal_branch_does_not_close_its_sibling() {
    let system = System {
        nvars: 1,
        equations: vec![],
        memberships: vec![],
    };
    let queue = VecDeque::from([
        (vec![Nfa::empty().nfa().clone()], vec![]),
        (
            vec![Nfa::literal(&[CodePoint::new(97).unwrap()]).nfa().clone()],
            vec![],
        ),
    ]);
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let (witness, closures, _) =
        search_queue(&system, &[], queue, NfaBudget::unbounded(), &control).unwrap();
    assert_eq!(
        witness.unwrap(),
        vec![(0, vec![CodePoint::new(97).unwrap()])]
    );
    assert_eq!(closures, vec![BranchClosure::EmptyVariable { variable: 0 }]);
}

/// The current language of a side: the concatenation of its pieces'
/// languages (a piece's variable language, or a literal).
fn concat_current(
    pieces: &[Piece],
    aut: &[Nfa],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    use crate::engine::nfa::operations::concat;
    use crate::engine::nfa::provenance::{NfaProvenance, Provenanced};
    let piece_nfa = |p: &Piece| -> Provenanced {
        match p {
            Piece::Var(v) => Provenanced::new(
                aut[idx_usize(*v)].clone(),
                NfaProvenance::Leaf(crate::regular_language::NfaSource::Mathematical),
            ),
            Piece::Lit(w) => Nfa::literal(w),
        }
    };
    let mut cur: Option<Provenanced> = None;
    for p in pieces {
        let a = piece_nfa(p);
        cur = Some(match cur {
            None => a,
            Some(c) => concat(c.nfa(), a.nfa(), &budget, control)?,
        });
    }
    Ok(match cur {
        Some(c) => c.nfa().clone(),
        None => Nfa::epsilon().nfa().clone(),
    })
}

/// Whether the language of one side is already included in the other's.
fn included(a: &Nfa, b: &Nfa, budget: NfaBudget, control: &CheckControl) -> Result<bool, NfaError> {
    Ok(super::stab_lazy::difference_word(a, b, budget, control)?.is_none())
}

#[test]
fn canonical_words_ignore_nfa_state_numbering() {
    use crate::engine::nfa::NfaBuilder;
    use crate::regular_language::NfaSource;
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let b = builder.add_state().unwrap();
    let a = builder.add_state().unwrap();
    let end = builder.add_state().unwrap();
    builder.set_start(b).unwrap();
    builder.set_start(a).unwrap();
    builder.set_accepting(end).unwrap();
    builder.add_labelled(b, 98, 98, end).unwrap();
    builder.add_labelled(a, 97, 97, end).unwrap();
    let aut = vec![builder.freeze().unwrap()];
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let witness = stable_witness(&aut, NfaBudget::unbounded(), &control)
        .unwrap()
        .unwrap();
    assert_eq!(witness, vec![(0, vec![CodePoint::new(97).unwrap()])]);
}

#[test]
fn search_work_exhaustion_is_not_a_branch_closure() {
    let system = System {
        nvars: 1,
        equations: vec![],
        memberships: vec![],
    };
    let queue = VecDeque::from([(vec![Nfa::universal().nfa().clone()], vec![])]);
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    assert!(matches!(
        search_queue(&system, &[], queue, NfaBudget::new(100, 100, 1), &control),
        Err(NfaError::Incomplete {
            bound: crate::engine::nfa::NfaBound::Work,
            ..
        })
    ));
}

#[cfg(test)]
#[path = "stab_retry_tests.rs"]
mod retry_tests;
