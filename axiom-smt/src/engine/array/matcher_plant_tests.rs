//! The matcher against a real reduction, adversarially: take the reduction's
//! own output and corrupt exactly one lemma (or one original) in each of a dozen
//! ways, then require the matcher to refuse the corrupted final list with the
//! right kind. A corruption the matcher misses would let a false or missing
//! array axiom reach the `QF_UF` certificate, so each case is a soundness probe.

use crate::certify::array_instances::{
    match_array_instances, InstanceBudget, RefusalKind, Verdict,
};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::{Context, Sort, Term};

use super::matcher_agreement_tests::{admit_reduce, by_hand, to_role_table, Problem};
use super::reduce::{ArrayInstance, ArrayReduction};
use super::{ArrayPair, ArrayRoles, StoreApplication};

const ALL: [Plant; 12] = [
    Plant::ExchangedIndices,
    Plant::DroppedDisjunct,
    Plant::ReplacedElement,
    Plant::ReplacedBaseArray,
    Plant::ExtensionalityNoNegation,
    Plant::ExtensionalityOneArray,
    Plant::WitnessReused,
    Plant::WitnessIsOriginal,
    Plant::WitnessNonConstant,
    Plant::NonRoleFunction,
    Plant::OriginalRemoved,
    Plant::OriginalChanged,
];

/// The corruptions the matcher must refuse, one per shape check it makes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Plant {
    /// An other-index lemma whose read index is swapped to the store's own index.
    ExchangedIndices,
    /// An other-index lemma with its index-equality disjunct deleted.
    DroppedDisjunct,
    /// A same-index lemma whose compared element is another element term.
    ReplacedElement,
    /// An other-index lemma whose read-over-base array is a different array.
    ReplacedBaseArray,
    /// An extensionality lemma with its negation deleted.
    ExtensionalityNoNegation,
    /// An extensionality lemma whose two reads are over one array.
    ExtensionalityOneArray,
    /// A second extensionality lemma reusing a first lemma's witness.
    WitnessReused,
    /// An extensionality lemma whose witness is a constant from the originals.
    WitnessIsOriginal,
    /// An extensionality lemma whose witness is a non-constant index term.
    WitnessNonConstant,
    /// A read-over-write lemma over a declared function that is not a role.
    NonRoleFunction,
    /// One original assertion deleted from the final list.
    OriginalRemoved,
    /// One original assertion replaced by a different term.
    OriginalChanged,
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// One by-hand problem admitted and reduced, ready to be corrupted.
struct Setup {
    context: Context,
    originals: Vec<Term>,
    assumptions: Vec<Term>,
    table: Vec<ArrayRoles>,
    reduction: ArrayReduction,
}

fn setup(problem: Problem) -> Setup {
    let mut context = problem.context;
    let originals = problem.assertions;
    let assumptions = problem.assumptions;
    let table = problem.table;
    let (_shape, reduction) = admit_reduce(&mut context, &originals, &assumptions, &table);
    Setup {
        context,
        originals,
        assumptions,
        table,
        reduction,
    }
}

fn role_by_sort(sort: Sort, table: &[ArrayRoles]) -> ArrayRoles {
    table
        .iter()
        .copied()
        .find(|role| role.array == sort)
        .unwrap()
}

fn other_index(reduction: &ArrayReduction) -> Option<(usize, StoreApplication, Term)> {
    reduction
        .lemmas
        .iter()
        .enumerate()
        .find_map(|(i, lemma)| match lemma.instance {
            ArrayInstance::OtherIndex { store, index, .. } => Some((i, store, index)),
            _ => None,
        })
}

/// The first other-index instance whose read index is not the store's own
/// index; the trivially-true one (read at the store's index) is excluded.
fn other_index_nontrivial(reduction: &ArrayReduction) -> Option<(usize, StoreApplication, Term)> {
    reduction
        .lemmas
        .iter()
        .enumerate()
        .find_map(|(i, lemma)| match lemma.instance {
            ArrayInstance::OtherIndex { store, index, .. } if store.index != index => {
                Some((i, store, index))
            }
            _ => None,
        })
}

fn same_index(reduction: &ArrayReduction) -> Option<(usize, StoreApplication)> {
    reduction
        .lemmas
        .iter()
        .enumerate()
        .find_map(|(i, lemma)| match lemma.instance {
            ArrayInstance::SameIndex { store, .. } => Some((i, store)),
            _ => None,
        })
}

fn extensionality(reduction: &ArrayReduction) -> Option<(usize, ArrayPair, Term)> {
    reduction
        .lemmas
        .iter()
        .enumerate()
        .find_map(|(i, lemma)| match lemma.instance {
            ArrayInstance::Extensionality { pair, witness, .. } => Some((i, pair, witness)),
            _ => None,
        })
}

fn all_extensionality(reduction: &ArrayReduction) -> Vec<(usize, ArrayPair, Term)> {
    reduction
        .lemmas
        .iter()
        .enumerate()
        .filter_map(|(i, lemma)| match lemma.instance {
            ArrayInstance::Extensionality { pair, witness, .. } => Some((i, pair, witness)),
            _ => None,
        })
        .collect()
}

fn any_store(reduction: &ArrayReduction) -> Option<StoreApplication> {
    reduction
        .lemmas
        .iter()
        .find_map(|lemma| match lemma.instance {
            ArrayInstance::SameIndex { store, .. } | ArrayInstance::OtherIndex { store, .. } => {
                Some(store)
            }
            _ => None,
        })
}

fn fresh(ctx: &mut Context, name: &str, sort: Sort) -> Term {
    let decl = ctx.declare(name, &[], sort).unwrap();
    ctx.apply(decl, &[]).unwrap()
}

fn finals_replacing(
    originals: &[Term],
    reduction: &ArrayReduction,
    pos: usize,
    bad: Term,
) -> Vec<Term> {
    let mut finals = originals.to_vec();
    for (i, lemma) in reduction.lemmas.iter().enumerate() {
        finals.push(if i == pos { bad } else { lemma.term });
    }
    finals
}

fn finals_with_extra(originals: &[Term], reduction: &ArrayReduction, extra: Term) -> Vec<Term> {
    let mut finals = originals.to_vec();
    for lemma in &reduction.lemmas {
        finals.push(lemma.term);
    }
    finals.push(extra);
    finals
}

/// Corrupt one lemma (or original) of the real reduction's output and return the
/// corrupted final list plus the refusal kind the matcher must produce. Returns
/// `None` when the problem lacks the structure the corruption needs.
fn build_bad(
    ctx: &mut Context,
    originals: &[Term],
    table: &[ArrayRoles],
    reduction: &ArrayReduction,
    kind: Plant,
) -> Option<(Vec<Term>, RefusalKind)> {
    match kind {
        Plant::ExchangedIndices => {
            let (pos, store, index) = other_index_nontrivial(reduction)?;
            let role = role_by_sort(ctx.term_sort(store.array).unwrap(), table);
            let disjunct = ctx.equal(store.index, index).unwrap();
            let sel = ctx.apply(role.select, &[store.term, store.index]).unwrap();
            let base = ctx.apply(role.select, &[store.array, index]).unwrap();
            let reads_eq = ctx.equal(sel, base).unwrap();
            let bad = ctx.or(&[disjunct, reads_eq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::DroppedDisjunct => {
            let (pos, store, index) = other_index(reduction)?;
            let role = role_by_sort(ctx.term_sort(store.array).unwrap(), table);
            let sel = ctx.apply(role.select, &[store.term, index]).unwrap();
            let base = ctx.apply(role.select, &[store.array, index]).unwrap();
            let bad = ctx.equal(sel, base).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::ReplacedElement => {
            let (pos, store) = same_index(reduction)?;
            let role = role_by_sort(ctx.term_sort(store.array).unwrap(), table);
            let other = fresh(ctx, "plant_replaced_el", role.element);
            let sel = ctx.apply(role.select, &[store.term, store.index]).unwrap();
            let bad = ctx.equal(sel, other).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::ReplacedBaseArray => {
            let (pos, store, index) = other_index(reduction)?;
            let role = role_by_sort(ctx.term_sort(store.array).unwrap(), table);
            let other = fresh(ctx, "plant_replaced_arr", role.array);
            let sel = ctx.apply(role.select, &[store.term, index]).unwrap();
            let base = ctx.apply(role.select, &[other, index]).unwrap();
            let idx_eq = ctx.equal(store.index, index).unwrap();
            let reads_eq = ctx.equal(sel, base).unwrap();
            let bad = ctx.or(&[idx_eq, reads_eq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::ExtensionalityNoNegation => {
            let (pos, pair, witness) = extensionality(reduction)?;
            let role = role_by_sort(ctx.term_sort(pair.left).unwrap(), table);
            let left = ctx.apply(role.select, &[pair.left, witness]).unwrap();
            let right = ctx.apply(role.select, &[pair.right, witness]).unwrap();
            let arrays_eq = ctx.equal(pair.left, pair.right).unwrap();
            let reads_eq = ctx.equal(left, right).unwrap();
            let bad = ctx.or(&[arrays_eq, reads_eq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::ExtensionalityOneArray => {
            let (pos, pair, witness) = extensionality(reduction)?;
            let role = role_by_sort(ctx.term_sort(pair.left).unwrap(), table);
            let left = ctx.apply(role.select, &[pair.left, witness]).unwrap();
            let right = ctx.apply(role.select, &[pair.left, witness]).unwrap();
            let arrays_eq = ctx.equal(pair.left, pair.right).unwrap();
            let reads_eq = ctx.equal(left, right).unwrap();
            let reads_neq = ctx.not(reads_eq).unwrap();
            let bad = ctx.or(&[arrays_eq, reads_neq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::WitnessReused => {
            let pairs = all_extensionality(reduction);
            if pairs.len() < 2 {
                return None;
            }
            let (pos_a, _pair_a, witness_a) = pairs[0];
            let (pos_b, pair_b, _witness_b) = pairs[1];
            let role = role_by_sort(ctx.term_sort(pair_b.left).unwrap(), table);
            let left = ctx.apply(role.select, &[pair_b.left, witness_a]).unwrap();
            let right = ctx.apply(role.select, &[pair_b.right, witness_a]).unwrap();
            let arrays_eq = ctx.equal(pair_b.left, pair_b.right).unwrap();
            let reads_eq = ctx.equal(left, right).unwrap();
            let reads_neq = ctx.not(reads_eq).unwrap();
            let bad = ctx.or(&[arrays_eq, reads_neq]).unwrap();
            let _ = pos_a;
            Some((
                finals_replacing(originals, reduction, pos_b, bad),
                RefusalKind::WitnessShared,
            ))
        }
        Plant::WitnessIsOriginal => {
            let (pos, pair, _witness) = extensionality(reduction)?;
            let store = any_store(reduction)?;
            let role = role_by_sort(ctx.term_sort(pair.left).unwrap(), table);
            let left = ctx.apply(role.select, &[pair.left, store.index]).unwrap();
            let right = ctx.apply(role.select, &[pair.right, store.index]).unwrap();
            let arrays_eq = ctx.equal(pair.left, pair.right).unwrap();
            let reads_eq = ctx.equal(left, right).unwrap();
            let reads_neq = ctx.not(reads_eq).unwrap();
            let bad = ctx.or(&[arrays_eq, reads_neq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::WitnessInOriginal,
            ))
        }
        Plant::WitnessNonConstant => {
            let (pos, pair, _witness) = extensionality(reduction)?;
            let role = role_by_sort(ctx.term_sort(pair.left).unwrap(), table);
            let i1 = fresh(ctx, "plant_i1", role.index);
            let i2 = fresh(ctx, "plant_i2", role.index);
            let cond = ctx.bool_const(true).unwrap();
            let idx = ctx.ite(cond, i1, i2).unwrap();
            let left = ctx.apply(role.select, &[pair.left, idx]).unwrap();
            let right = ctx.apply(role.select, &[pair.right, idx]).unwrap();
            let arrays_eq = ctx.equal(pair.left, pair.right).unwrap();
            let reads_eq = ctx.equal(left, right).unwrap();
            let reads_neq = ctx.not(reads_eq).unwrap();
            let bad = ctx.or(&[arrays_eq, reads_neq]).unwrap();
            Some((
                finals_replacing(originals, reduction, pos, bad),
                RefusalKind::WitnessNotConstant,
            ))
        }
        Plant::NonRoleFunction => {
            let role = table[0];
            let arr = fresh(ctx, "plant_nr_arr", role.array);
            let idx = fresh(ctx, "plant_nr_idx", role.index);
            let el = fresh(ctx, "plant_nr_el", role.element);
            let sel2 = ctx
                .declare("plant_nr_sel", &[role.array, role.index], role.element)
                .unwrap();
            let sto2 = ctx
                .declare(
                    "plant_nr_sto",
                    &[role.array, role.index, role.element],
                    role.array,
                )
                .unwrap();
            let store = ctx.apply(sto2, &[arr, idx, el]).unwrap();
            let sel = ctx.apply(sel2, &[store, idx]).unwrap();
            let bad = ctx.equal(sel, el).unwrap();
            Some((
                finals_with_extra(originals, reduction, bad),
                RefusalKind::NotAnInstance,
            ))
        }
        Plant::OriginalRemoved => {
            if originals.is_empty() {
                return None;
            }
            let removed = originals[originals.len() - 1];
            let mut finals = originals[..originals.len() - 1].to_vec();
            for lemma in &reduction.lemmas {
                finals.push(lemma.term);
            }
            // The removal only takes effect when no lemma duplicates the removed
            // term; otherwise the original is still present and the matcher
            // accepts correctly.
            if finals.contains(&removed) {
                return None;
            }
            Some((finals, RefusalKind::OriginalMissing))
        }
        Plant::OriginalChanged => {
            if originals.is_empty() {
                return None;
            }
            let changed = originals[0];
            let mut finals = vec![ctx.bool_const(false).unwrap()];
            for &original in &originals[1..] {
                finals.push(original);
            }
            for lemma in &reduction.lemmas {
                finals.push(lemma.term);
            }
            // The change only takes effect when no lemma duplicates the changed
            // term; otherwise the original is still present and the matcher
            // accepts correctly.
            if finals.contains(&changed) {
                return None;
            }
            Some((finals, RefusalKind::OriginalMissing))
        }
    }
}

fn expect_refused(
    context: &Context,
    originals: &[Term],
    assumptions: &[Term],
    finals: &[Term],
    table: &[ArrayRoles],
    expected: RefusalKind,
) {
    let roles = to_role_table(table);
    let verdict = match_array_instances(
        context,
        originals,
        assumptions,
        finals,
        &roles,
        InstanceBudget::unbounded(),
        &control(),
    );
    match verdict {
        Verdict::Refused(refused) => {
            assert!(
                refused
                    .refusals()
                    .iter()
                    .any(|refusal| refusal.kind == expected),
                "expected {:?}, got {:?} (finals len {})",
                expected,
                refused.refusals(),
                finals.len()
            );
        }
        other => panic!(
            "expected Refused, got {:?} (finals len {})",
            other,
            finals.len()
        ),
    }
}

#[test]
fn planted_lemmas_are_refused_with_the_expected_kind() {
    let mut per_kind = vec![0usize; ALL.len()];
    let mut total = 0usize;
    for problem in by_hand().into_iter() {
        let mut setup = setup(problem);
        for (k, &kind) in ALL.iter().enumerate() {
            if let Some((finals, expected)) = build_bad(
                &mut setup.context,
                &setup.originals,
                &setup.table,
                &setup.reduction,
                kind,
            ) {
                expect_refused(
                    &setup.context,
                    &setup.originals,
                    &setup.assumptions,
                    &finals,
                    &setup.table,
                    expected,
                );
                per_kind[k] += 1;
                total += 1;
            }
        }
    }
    for (k, &kind) in ALL.iter().enumerate() {
        assert!(
            per_kind[k] >= 3,
            "planted kind {:?} applied to only {} by-hand problems",
            kind,
            per_kind[k]
        );
    }
    println!(
        "planted: {} kinds, {} cases, all refused with the expected kind",
        ALL.len(),
        total
    );
}
