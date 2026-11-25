use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::{Context, Sort, Term};

use super::reference_table::Counts;
use super::*;

/// One class of the reference table's per-row counts, as the crate reports it.
#[derive(Clone, Copy)]
pub(super) enum CrateClass {
    SameIndex,
    OtherIndex,
    Extensionality,
    Witnesses,
    Total,
}

/// The count the crate reports for one class, given the table's counts, under the crate's
/// current counting definition: the read-over-write of a store at its own index is counted in
/// both the same-index and the other-index classes, so other-index and the total are the
/// table's value plus the row's own-index instances. Every count assertion in the table tests
/// goes through this; when the crate follows the reference the other-index and total arms
/// become the table's values.
pub(super) fn crate_count(class: CrateClass, counts: &Counts) -> u64 {
    match class {
        CrateClass::SameIndex => counts.row,
        CrateClass::OtherIndex => counts.other + counts.row,
        CrateClass::Extensionality => counts.ext,
        CrateClass::Witnesses => counts.witnesses,
        CrateClass::Total => counts.instances_raw + counts.row,
    }
}

pub(super) fn roles(context: &mut Context, array: Sort, index: Sort, element: Sort) -> ArrayRoles {
    ArrayRoles {
        array,
        index,
        element,
        select: context.declare("select", &[array, index], element).unwrap(),
        store: context
            .declare("store", &[array, index, element], array)
            .unwrap(),
        constant_array: None,
    }
}

pub(super) fn constant(context: &mut Context, name: &str, sort: Sort) -> Term {
    let symbol = context.declare(name, &[], sort).unwrap();
    context.apply(symbol, &[]).unwrap()
}

pub(super) fn check(
    context: &Context,
    roots: &[Term],
    table: &[ArrayRoles],
) -> Result<AdmittedShape, ArrayRefusal> {
    admit(
        context,
        roots,
        &[],
        table,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
}

pub(super) struct Fixture {
    pub(super) context: Context,
    pub(super) roles: ArrayRoles,
    pub(super) a: Term,
    pub(super) b: Term,
    pub(super) c: Term,
    pub(super) d: Term,
    pub(super) i: Term,
    pub(super) j: Term,
    pub(super) e: Term,
    pub(super) condition: Term,
}

impl Fixture {
    pub(super) fn new() -> Self {
        let mut context = Context::new();
        let array = context.fresh_sort("A").unwrap();
        let index = context.fresh_sort("I").unwrap();
        let element = context.fresh_sort("E").unwrap();
        let roles = roles(&mut context, array, index, element);
        let a = constant(&mut context, "a", array);
        let b = constant(&mut context, "b", array);
        let c = constant(&mut context, "c", array);
        let d = constant(&mut context, "d", array);
        let i = constant(&mut context, "i", index);
        let j = constant(&mut context, "j", index);
        let e = constant(&mut context, "e", element);
        let boolean = context.bool_sort();
        let condition = constant(&mut context, "p", boolean);
        Self {
            context,
            roles,
            a,
            b,
            c,
            d,
            i,
            j,
            e,
            condition,
        }
    }

    pub(super) fn store(&mut self, array: Term, index: Term) -> Term {
        self.context
            .apply(self.roles.store, &[array, index, self.e])
            .unwrap()
    }

    pub(super) fn select(&mut self, array: Term, index: Term) -> Term {
        self.context
            .apply(self.roles.select, &[array, index])
            .unwrap()
    }

    pub(super) fn check(&self, roots: &[Term]) -> AdmittedShape {
        check(&self.context, roots, &[self.roles]).unwrap()
    }

    pub(super) fn expected(
        &self,
        terms: &[Term],
        selects: &[SelectApplication],
        stores: &[StoreApplication],
        pairs: &[ArrayPair],
        indices: &[Term],
        instances: u64,
    ) -> (Vec<ArrayShape>, Vec<IndexSet>, u64) {
        let mut terms = terms.to_vec();
        terms.sort_by_key(|term| term.identity_key());
        let mut selects = selects.to_vec();
        selects.sort_by_key(|item| item.term.identity_key());
        let mut stores = stores.to_vec();
        stores.sort_by_key(|item| item.term.identity_key());
        let mut pairs = pairs.to_vec();
        pairs.sort_by_key(|pair| (pair.left.identity_key(), pair.right.identity_key()));
        let mut indices = indices.to_vec();
        indices.sort_by_key(|term| term.identity_key());
        (
            vec![ArrayShape {
                roles: self.roles,
                terms,
                selects,
                stores,
                pairs: pairs.clone(),
            }],
            vec![IndexSet {
                sort: self.roles.index,
                terms: indices,
                witnesses: pairs.len() as u64,
            }],
            instances,
        )
    }
}

pub(super) fn contents(shape: AdmittedShape) -> (Vec<ArrayShape>, Vec<IndexSet>, u64) {
    (shape.arrays, shape.indices, shape.instances)
}

pub(super) fn small_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}
