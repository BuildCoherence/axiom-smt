//! Runs the admission and the reduction, then gives the independent instance
//! matcher the originals and the finals and requires the two to agree on every
//! problem: the same acceptance, the same per-class counts, and the same
//! witness constants. A disagreement is a defect of one of the two sides, not
//! of this test.

use std::collections::{BTreeMap, BTreeSet};

use crate::certify::array_instances::{
    match_array_instances, AcceptedCounts, ArrayRole, InstanceBudget, RoleTable, Verdict,
};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::{Context, Term};

use super::admit::admit;
use super::reduce::{reduce, ArrayInstance, ArrayReduction, LemmaClass};
use super::test_support::{constant, roles, Fixture};
use super::{AdmittedShape, ArrayBudget, ArrayRoles};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// The role table the matcher reads, built from the engine's role rows. The
/// engine row's `array`, `index`, and `element` sorts map to the matcher's
/// `array_sort`, `index_sort`, and `element_sort`; its `select` and `store`
/// declarations map to the matcher's `select` and `store` symbols. The engine
/// row's `constant_array` is unused here.
pub(super) fn to_role_table(table: &[ArrayRoles]) -> RoleTable {
    RoleTable::new(
        table
            .iter()
            .map(|row| ArrayRole {
                array_sort: row.array,
                index_sort: row.index,
                element_sort: row.element,
                select: row.select,
                store: row.store,
            })
            .collect(),
    )
}

/// The typed refusal the count comparison returns when the matcher's accepted
/// total does not equal the admission's instance count. It names both numbers
/// so a later seam can report the shortfall without re-deriving it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct InstanceCountRefusal {
    pub(super) admitted: u64,
    pub(super) accepted: u64,
}

/// Compares the sum of the matcher's three accepted classes against the
/// admission's instance count. Equal is `Ok`; unequal is a refusal carrying
/// both numbers.
pub(super) fn instance_count_matches(
    admitted: &AdmittedShape,
    accepted: &AcceptedCounts,
) -> Result<(), InstanceCountRefusal> {
    let total = (accepted.same_index + accepted.other_index + accepted.extensionality) as u64;
    if total == admitted.instances {
        Ok(())
    } else {
        Err(InstanceCountRefusal {
            admitted: admitted.instances,
            accepted: total,
        })
    }
}

/// Counts the three instance classes over the reduction's retained lemmas,
/// trusting only the reduction's own class tags for this cross-check.
pub(super) fn reduction_classes(reduction: &ArrayReduction) -> (u64, u64, u64) {
    let mut same = 0u64;
    let mut other = 0u64;
    let mut extensionality = 0u64;
    for lemma in &reduction.lemmas {
        match lemma.instance.class() {
            LemmaClass::SameIndex => same += 1,
            LemmaClass::OtherIndex => other += 1,
            LemmaClass::Extensionality => extensionality += 1,
        }
    }
    (same, other, extensionality)
}

/// Every term reachable from the roots, as identity keys.
fn reachable_keys(context: &Context, roots: &[Term]) -> BTreeSet<(u64, u64, u64, u32)> {
    let mut pending = roots.to_vec();
    let mut seen = BTreeSet::new();
    while let Some(term) = pending.pop() {
        if seen.insert(term.identity_key()) {
            pending.extend(context.term(term).unwrap().arguments());
        }
    }
    seen
}

/// Audits the reduction's witness list without trusting it: each witness is a
/// fresh nullary constant of its index sort named `__array_w<n>`, none occurs
/// in an original or assumption, and each is the bare witness of exactly one
/// extensionality lemma. Returns the number of witnesses.
pub(super) fn witness_audit(
    context: &Context,
    originals: &[Term],
    assumptions: &[Term],
    reduction: &ArrayReduction,
) -> usize {
    let originals = reachable_keys(
        context,
        originals
            .iter()
            .chain(assumptions)
            .copied()
            .collect::<Vec<_>>()
            .as_slice(),
    );
    let mut constants = BTreeSet::new();
    for (position, witness) in reduction.witnesses.iter().enumerate() {
        let view = context.term(witness.term).unwrap();
        let declaration = match view.operator {
            crate::term::Operator::Apply(declaration) => declaration,
            _ => panic!("witness {position} is not a constant"),
        };
        assert!(
            view.argument_indices().is_empty(),
            "witness {position} is not nullary"
        );
        let declared = context.declaration(declaration).unwrap();
        assert!(
            declared.arguments.is_empty(),
            "witness {position} is not nullary"
        );
        assert_eq!(
            declared.result,
            context.term_sort(witness.term).unwrap(),
            "witness {position} sort"
        );
        assert_eq!(
            declared.name,
            format!("__array_w{position}"),
            "witness {position} name"
        );
        assert!(
            constants.insert(witness.term.identity_key()),
            "witness constant repeated"
        );
        assert!(
            !originals.contains(&witness.term.identity_key()),
            "witness {position} occurs in an original or assumption"
        );
    }
    let mut uses: BTreeMap<(u64, u64, u64, u32), u64> = BTreeMap::new();
    for lemma in &reduction.lemmas {
        if let ArrayInstance::Extensionality { witness, .. } = lemma.instance {
            *uses.entry(witness.identity_key()).or_insert(0) += 1;
        }
    }
    assert_eq!(
        uses.len(),
        reduction.witnesses.len(),
        "witness set differs from the extensionality instances"
    );
    for (key, count) in &uses {
        assert_eq!(
            *count, 1,
            "witness {key:?} is the bare witness of *count lemmas"
        );
    }
    reduction.witnesses.len()
}

pub(super) struct Audit {
    pub(super) accepted: AcceptedCounts,
    /// The reduction's class counts, as `(same_index, other_index, extensionality)`.
    pub(super) reduction_classes: (u64, u64, u64),
    pub(super) instances: u64,
    pub(super) witnesses: usize,
    pub(super) lemma_terms: Vec<Term>,
}

/// Admits and reduces on one context, leaving the witness declarations and
/// every lemma term in it for the matcher to read.
pub(super) fn admit_reduce(
    context: &mut Context,
    assertions: &[Term],
    assumptions: &[Term],
    table: &[ArrayRoles],
) -> (AdmittedShape, ArrayReduction) {
    let budget = ArrayBudget::default();
    let shape = admit(context, assertions, assumptions, table, &budget, &control()).unwrap();
    let reduction = reduce(context, &shape, &budget, &control()).unwrap();
    (shape, reduction)
}

fn is_accepted(verdict: &Verdict) -> bool {
    matches!(verdict, Verdict::Accepted(_))
}

/// The final assertion list a reduction feeds the matcher: the originals in
/// order, then every retained lemma term.
pub(super) fn build_finals(assertions: &[Term], lemmas: &[Term]) -> Vec<Term> {
    assertions.iter().chain(lemmas).copied().collect()
}

/// The matcher run over one problem: the finals are the originals followed by
/// every retained lemma term, and the assumptions pass through untouched.
pub(super) fn match_finals(
    context: &Context,
    assertions: &[Term],
    assumptions: &[Term],
    finals: &[Term],
    table: &[ArrayRoles],
) -> Verdict {
    let roles = to_role_table(table);
    match_array_instances(
        context,
        assertions,
        assumptions,
        finals,
        &roles,
        InstanceBudget::unbounded(),
        &control(),
    )
}

/// Admit, reduce, match, and require agreement of the three things that must
/// agree: acceptance, the per-class counts, and the witness audit.
pub(super) fn audit(
    context: &mut Context,
    assertions: &[Term],
    assumptions: &[Term],
    table: &[ArrayRoles],
) -> Audit {
    let (shape, reduction) = admit_reduce(context, assertions, assumptions, table);
    let witnesses = witness_audit(context, assertions, assumptions, &reduction);
    let reduction_classes = reduction_classes(&reduction);
    let lemma_terms: Vec<Term> = reduction.lemmas.iter().map(|lemma| lemma.term).collect();
    let finals = build_finals(assertions, &lemma_terms);
    let verdict = match_finals(context, assertions, assumptions, &finals, table);
    let accepted = match &verdict {
        Verdict::Accepted(counts) => *counts,
        other => panic!("matcher refused a genuine reduction: {other:?}"),
    };
    assert_eq!(
        (
            accepted.same_index,
            accepted.other_index,
            accepted.extensionality
        ),
        (
            reduction_classes.0 as usize,
            reduction_classes.1 as usize,
            reduction_classes.2 as usize
        ),
        "class counts differ between the matcher and the reduction"
    );
    assert!(
        instance_count_matches(&shape, &accepted).is_ok(),
        "accepted total differs from the admission's instance count"
    );
    Audit {
        accepted,
        reduction_classes,
        instances: shape.instances,
        witnesses,
        lemma_terms,
    }
}

/// One by-hand problem: a context, its original assertions and assumptions,
/// and the role table that admits it.
pub(super) struct Problem {
    pub(super) context: Context,
    pub(super) assertions: Vec<Term>,
    pub(super) assumptions: Vec<Term>,
    pub(super) table: Vec<ArrayRoles>,
}

impl Problem {
    pub(super) fn audit(&mut self) -> Audit {
        audit(
            &mut self.context,
            &self.assertions,
            &self.assumptions,
            &self.table,
        )
    }
}

fn p_one_store() -> Problem {
    let mut f = Fixture::new();
    let s = f.store(f.a, f.i);
    let read = f.select(s, f.i);
    let eq = f.context.equal(read, f.e).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_store_chain() -> Problem {
    let mut f = Fixture::new();
    let e2 = constant(&mut f.context, "e2", f.roles.element);
    let s1 = f.store(f.a, f.i);
    let s2 = f.context.apply(f.roles.store, &[s1, f.j, e2]).unwrap();
    let left = f.select(s2, f.i);
    let right = f.select(f.a, f.i);
    let eq = f.context.equal(left, right).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_two_stores_one_index() -> Problem {
    let mut f = Fixture::new();
    let e2 = constant(&mut f.context, "e2", f.roles.element);
    let s1 = f.store(f.a, f.i);
    let s2 = f.context.apply(f.roles.store, &[f.a, f.i, e2]).unwrap();
    let r1 = f.select(s1, f.i);
    let r2 = f.select(s2, f.i);
    let eq1 = f.context.equal(r1, f.e).unwrap();
    let eq2 = f.context.equal(r2, e2).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq1, eq2],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_equality_arrays() -> Problem {
    let mut f = Fixture::new();
    let ab = f.context.equal(f.a, f.b).unwrap();
    let bc = f.context.equal(f.b, f.c).unwrap();
    Problem {
        context: f.context,
        assertions: vec![ab, bc],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_distinct_four() -> Problem {
    let mut f = Fixture::new();
    let d = f.context.distinct(&[f.a, f.b, f.c, f.d]).unwrap();
    Problem {
        context: f.context,
        assertions: vec![d],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_ite_array() -> Problem {
    let mut f = Fixture::new();
    let ite = f.context.ite(f.condition, f.a, f.b).unwrap();
    let eq = f.context.equal(ite, f.a).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_store_under_ite() -> Problem {
    let mut f = Fixture::new();
    let s = f.store(f.a, f.i);
    let ite = f.context.ite(f.condition, s, f.b).unwrap();
    let left = f.select(ite, f.j);
    let right = f.select(f.a, f.j);
    let eq = f.context.equal(left, right).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_two_sorts_diff_index() -> Problem {
    let mut f = Fixture::new();
    let array2 = f.context.fresh_sort("B").unwrap();
    let index2 = f.context.fresh_sort("J").unwrap();
    let element2 = f.context.fresh_sort("K").unwrap();
    let second = roles(&mut f.context, array2, index2, element2);
    let x = constant(&mut f.context, "x", array2);
    let j = constant(&mut f.context, "j2", index2);
    let k = constant(&mut f.context, "k", element2);
    let sx = f.store(f.a, f.i);
    let sy = f.context.apply(second.store, &[x, j, k]).unwrap();
    let r1 = f.select(sx, f.i);
    let eq1 = f.context.equal(r1, f.e).unwrap();
    let read2 = f.context.apply(second.select, &[sy, j]).unwrap();
    let eq2 = f.context.equal(read2, k).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq1, eq2],
        assumptions: vec![],
        table: vec![f.roles, second],
    }
}

fn p_assumption_pair() -> Problem {
    let mut f = Fixture::new();
    let read = f.select(f.a, f.i);
    let eq = f.context.equal(read, f.e).unwrap();
    let pair = f.context.distinct(&[f.a, f.b]).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq],
        assumptions: vec![pair],
        table: vec![f.roles],
    }
}

fn p_shared_subterms() -> Problem {
    let mut f = Fixture::new();
    let s = f.store(f.a, f.i);
    let read = f.select(s, f.i);
    let left = f.select(s, f.j);
    let right = f.select(f.b, f.j);
    let eq1 = f.context.equal(read, f.e).unwrap();
    let eq2 = f.context.equal(left, right).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq1, eq2],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_no_array_comparison() -> Problem {
    let mut f = Fixture::new();
    let e2 = constant(&mut f.context, "e2", f.roles.element);
    let s1 = f.store(f.a, f.i);
    let s2 = f.context.apply(f.roles.store, &[f.b, f.j, e2]).unwrap();
    let r1 = f.select(s1, f.i);
    let r2 = f.select(s2, f.j);
    let eq1 = f.context.equal(r1, f.e).unwrap();
    let eq2 = f.context.equal(r2, e2).unwrap();
    Problem {
        context: f.context,
        assertions: vec![eq1, eq2],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_no_store() -> Problem {
    let mut f = Fixture::new();
    let d = f.context.distinct(&[f.a, f.b]).unwrap();
    Problem {
        context: f.context,
        assertions: vec![d],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_rich_one() -> Problem {
    let mut f = Fixture::new();
    let ab = f.context.distinct(&[f.a, f.b]).unwrap();
    let bc = f.context.distinct(&[f.b, f.c]).unwrap();
    let s = f.store(f.a, f.i);
    let left = f.select(s, f.j);
    let right = f.select(f.a, f.j);
    let read = f.context.equal(left, right).unwrap();
    Problem {
        context: f.context,
        assertions: vec![ab, bc, read],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_rich_two() -> Problem {
    let mut f = Fixture::new();
    let e2 = constant(&mut f.context, "e2", f.roles.element);
    let ab = f.context.distinct(&[f.a, f.b]).unwrap();
    let bc = f.context.distinct(&[f.b, f.c]).unwrap();
    let s1 = f.store(f.a, f.i);
    let s2 = f.context.apply(f.roles.store, &[f.c, f.j, e2]).unwrap();
    let left = f.select(s1, f.j);
    let right = f.select(f.a, f.j);
    let read = f.context.equal(left, right).unwrap();
    let r2 = f.select(s2, f.j);
    let read2 = f.context.equal(r2, e2).unwrap();
    Problem {
        context: f.context,
        assertions: vec![ab, bc, read, read2],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

fn p_rich_three() -> Problem {
    let mut f = Fixture::new();
    let abc = f.context.distinct(&[f.a, f.b, f.c]).unwrap();
    let s = f.store(f.a, f.i);
    let left = f.select(s, f.j);
    let right = f.select(f.a, f.j);
    let read = f.context.equal(left, right).unwrap();
    Problem {
        context: f.context,
        assertions: vec![abc, read],
        assumptions: vec![],
        table: vec![f.roles],
    }
}

pub(super) fn by_hand() -> Vec<Problem> {
    vec![
        p_one_store(),
        p_store_chain(),
        p_two_stores_one_index(),
        p_equality_arrays(),
        p_distinct_four(),
        p_ite_array(),
        p_store_under_ite(),
        p_two_sorts_diff_index(),
        p_assumption_pair(),
        p_shared_subterms(),
        p_no_array_comparison(),
        p_no_store(),
        p_rich_one(),
        p_rich_two(),
        p_rich_three(),
    ]
}

/// A deterministic xorshift random source; fixes a whole generated family.
pub(super) struct Rng(u64);

impl Rng {
    pub(super) fn new(seed: u64) -> Self {
        Self(seed)
    }
    pub(super) fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

/// One generated problem, distinct by `serial`: a store chain of varying depth
/// over one array sort, with occasional distinct, ite, and assumption mix-ins.
/// Admits, reduces, and audits agreement (panics on any mismatch).
pub(super) fn generated_agree(seed: u64, serial: usize) -> Audit {
    let mut rng = Rng::new(seed ^ (serial as u64).wrapping_mul(0x9E3779B97F4A7C15));
    let n_stores = 1 + serial % 5;
    let use_distinct = serial.is_multiple_of(2);
    let use_ite = rng.next().is_multiple_of(4);
    let use_assumption = rng.next().is_multiple_of(5);

    let mut f = Fixture::new();
    let (index_sort, element_sort, array_sort) = (f.roles.index, f.roles.element, f.roles.array);
    let mut assertions: Vec<Term> = Vec::new();
    let mut assumptions: Vec<Term> = Vec::new();

    let mut written = f.a;
    let mut first_read = None;
    let mut last_read = None;
    let mut last_element = None;
    for s in 0..n_stores {
        let idx = constant(&mut f.context, &format!("idx_{s}"), index_sort);
        let el = constant(&mut f.context, &format!("el_{s}"), element_sort);
        written = f.context.apply(f.roles.store, &[written, idx, el]).unwrap();
        let read = f.context.apply(f.roles.select, &[written, idx]).unwrap();
        last_read = Some(read);
        last_element = Some(el);
        first_read = first_read.or(Some(read));
    }
    if let (Some(read), Some(el)) = (last_read, last_element) {
        assertions.push(f.context.equal(read, el).unwrap());
    }
    if use_distinct {
        if let (Some(r1), Some(r2)) = (first_read, last_read) {
            if r1 != r2 {
                assertions.push(f.context.distinct(&[r1, r2]).unwrap());
            }
        }
    }
    if use_ite {
        let ite = f.context.ite(f.condition, f.a, f.b).unwrap();
        assertions.push(f.context.equal(ite, f.a).unwrap());
    }
    if use_assumption {
        let x = constant(&mut f.context, "asm_x", array_sort);
        let y = constant(&mut f.context, "asm_y", array_sort);
        let idx = constant(&mut f.context, "asm_i", index_sort);
        let left = f.context.apply(f.roles.select, &[x, idx]).unwrap();
        let right = f.context.apply(f.roles.select, &[y, idx]).unwrap();
        assumptions.push(f.context.distinct(&[left, right]).unwrap());
    }

    audit(&mut f.context, &assertions, &assumptions, &[f.roles])
}

#[test]
fn agreement_holds_on_the_seeded_family() {
    const SEED: u64 = 0x5EED_AC7A_5EED_AC77;
    const COUNT: usize = 2_000;
    let mut accepted = 0usize;
    for serial in 0..COUNT {
        let a = generated_agree(SEED, serial);
        accepted += a.lemma_terms.len();
    }
    assert!(
        accepted >= COUNT,
        "each generated problem emits at least one accepted lemma; the family must be non-trivial"
    );
    println!("family: {COUNT} problems (seed {SEED:#x}), {accepted} accepted lemmas");
}

#[test]
fn agreement_holds_on_every_by_hand_problem() {
    let mut problems = by_hand();
    assert!(problems.len() >= 14, "need at least 14 by-hand problems");
    let mut accepted = 0usize;
    for problem in problems.iter_mut() {
        let a = problem.audit();
        accepted += a.lemma_terms.len();
        println!(
            "by-hand: instances={} classes={:?} witnesses={} lemmas={}",
            a.instances,
            a.reduction_classes,
            a.witnesses,
            a.lemma_terms.len()
        );
    }
    println!(
        "by-hand total: {} problems, {} accepted lemmas",
        problems.len(),
        accepted
    );
}

// Shapes the reduction emits that the first unit's matcher did not anticipate,
// each shown to be accepted, with the reason that acceptance is right.

/// A trivially-true other-index lemma: the read is at the store's own index, so
/// the index-equality disjunct is `i = i` and the whole lemma holds for free.
/// Accepted: a valid instance is still valid when it happens to be true.
#[test]
fn a_trivially_true_other_index_is_accepted() {
    let mut f = Fixture::new();
    let s = f.store(f.a, f.i);
    let sel = f.select(s, f.i);
    let base = f.select(f.a, f.i);
    let disjunct = f.context.equal(f.i, f.i).unwrap();
    let reads = f.context.equal(sel, base).unwrap();
    let lemma = f.context.or(&[disjunct, reads]).unwrap();
    let verdict = match_finals(&f.context, &[], &[], &[lemma], &[f.roles]);
    assert!(
        matches!(&verdict, Verdict::Accepted(c) if c.other_index == 1),
        "got {:?}",
        verdict
    );
}

/// The same read-over-write lemma, twice. Accepted (both occurrences counted):
/// a valid instance stays valid when repeated, so the extra copy cannot make a
/// satisfiable final set unsatisfiable. The count comparison is what would
/// catch an unexpected extra copy, not the matcher.
#[test]
fn a_repeated_valid_instance_is_accepted() {
    let mut f = Fixture::new();
    let s = f.store(f.a, f.i);
    let read = f.select(s, f.i);
    let lemma = f.context.equal(read, f.e).unwrap();
    let verdict = match_finals(&f.context, &[], &[], &[lemma, lemma], &[f.roles]);
    assert!(
        matches!(&verdict, Verdict::Accepted(c) if c.same_index == 2),
        "got {:?}",
        verdict
    );
}

/// A store written at a select index: the element sort is the index sort, so
/// the select is index-sorted and can serve as a store's index. Accepted: the
/// read-over-write instance holds for every choice of terms, so the index need
/// not be a constant.
#[test]
fn an_instance_whose_index_is_a_select_is_accepted() {
    let mut ctx = Context::new();
    let array = ctx.fresh_sort("A").unwrap();
    let index = ctx.fresh_sort("I").unwrap();
    let element = index;
    let role = roles(&mut ctx, array, index, element);
    let a = constant(&mut ctx, "a", array);
    let i = constant(&mut ctx, "i", index);
    let e = constant(&mut ctx, "e", element);
    let inner = ctx.apply(role.select, &[a, i]).unwrap();
    let s = ctx.apply(role.store, &[a, inner, e]).unwrap();
    let read = ctx.apply(role.select, &[s, inner]).unwrap();
    let lemma = ctx.equal(read, e).unwrap();
    let verdict = match_finals(&ctx, &[], &[], &[lemma], &[role]);
    assert!(
        matches!(&verdict, Verdict::Accepted(c) if c.same_index == 1),
        "got {:?}",
        verdict
    );
}

/// The count comparison: an equal total is accepted, and an unequal total is a
/// typed refusal naming both the admission's count and the accepted total.
#[test]
fn the_count_comparison_is_equal_or_a_typed_refusal() {
    let admitted = AdmittedShape {
        roots: vec![],
        arrays: vec![],
        indices: vec![],
        instances: 5,
        nodes: 0,
    };
    let equal = AcceptedCounts {
        same_index: 2,
        other_index: 2,
        extensionality: 1,
    };
    assert!(instance_count_matches(&admitted, &equal).is_ok());
    let short = AcceptedCounts {
        same_index: 2,
        other_index: 2,
        extensionality: 0,
    };
    assert_eq!(
        instance_count_matches(&admitted, &short).unwrap_err(),
        InstanceCountRefusal {
            admitted: 5,
            accepted: 4
        }
    );
}

/// Dropping one lemma is invisible to the matcher: fewer lemmas refute less, so
/// a dropped true lemma cannot turn a valid `unsat` into a wrong one. The count
/// comparison catches it, because the accepted total now falls short of the
/// admission's instance count.
#[test]
fn a_dropped_lemma_is_accepted_but_the_count_refuses() {
    let problem = by_hand().into_iter().next().unwrap();
    let mut context = problem.context;
    let originals = problem.assertions;
    let assumptions = problem.assumptions;
    let table = problem.table;
    let (shape, reduction) = admit_reduce(&mut context, &originals, &assumptions, &table);
    assert!(!reduction.lemmas.is_empty(), "need a lemma to drop");
    let lemmas: Vec<Term> = reduction.lemmas.iter().map(|lemma| lemma.term).collect();
    let full = build_finals(&originals, &lemmas);
    let full_verdict = match_finals(&context, &originals, &assumptions, &full, &table);
    let Verdict::Accepted(full_counts) = &full_verdict else {
        panic!("full finals should be accepted, got {:?}", full_verdict);
    };
    assert_eq!(
        (full_counts.same_index + full_counts.other_index + full_counts.extensionality) as u64,
        shape.instances,
        "the full accepted total must equal the admission's instance count"
    );
    let mut dropped = lemmas;
    dropped.pop();
    let dropped_finals = build_finals(&originals, &dropped);
    let dropped_verdict = match_finals(&context, &originals, &assumptions, &dropped_finals, &table);
    let Verdict::Accepted(dropped_counts) = &dropped_verdict else {
        panic!(
            "a dropped lemma must still be accepted by the matcher, got {:?}",
            dropped_verdict
        );
    };
    let refusal = instance_count_matches(&shape, dropped_counts).unwrap_err();
    assert_eq!(
        refusal,
        InstanceCountRefusal {
            admitted: shape.instances,
            accepted: shape.instances - 1
        }
    );
}
