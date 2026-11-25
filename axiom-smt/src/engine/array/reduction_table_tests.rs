//! The eager reduction over the reference table: the per-class lemma counts equal the table's,
//! the checked QF_UF of the abstract originals plus the lemmas answers the table's status,
//! and nothing partial is returned over the bound.

use crate::check_control::CheckControl;
use crate::query::CheckLimits;

use super::admit;
use super::reduce::{reduce, ArrayReduction, LemmaClass};
use super::reduce_tests::decide;
use super::reference_table::{self as table, Expected, SolverStatus};
use super::test_support::{crate_count, CrateClass};
use super::{
    AdmittedShape, ArrayBound, ArrayBudget, ArrayOperation, ArrayRefusal, DEFAULT_LEMMA_BOUND,
};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn admitted(rows: &[table::Row]) -> Vec<&table::Row> {
    rows.iter()
        .filter(|row| row.expected == Expected::Admitted)
        .collect()
}

fn load_and_admit(row: &table::Row) -> (table::LoadedRow, AdmittedShape) {
    let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
    let shape = admit(
        &loaded.problem.context,
        &loaded.problem.assertions,
        &[],
        &loaded.roles,
        &ArrayBudget::default(),
        &control(),
    )
    .unwrap_or_else(|refusal| {
        panic!(
            "{}: the table admits this row but the admission refused: {refusal:?}",
            row.name
        )
    });
    (loaded, shape)
}

fn count_by_class(result: &ArrayReduction) -> (u64, u64, u64) {
    let mut extensionality = 0;
    let mut same_index = 0;
    let mut other_index = 0;
    for lemma in &result.lemmas {
        match lemma.instance.class() {
            LemmaClass::Extensionality => extensionality += 1,
            LemmaClass::SameIndex => same_index += 1,
            LemmaClass::OtherIndex => other_index += 1,
        }
    }
    (extensionality, same_index, other_index)
}

fn largest_library_row(rows: &[table::Row]) -> &table::Row {
    rows.iter()
        .filter(|row| !row.name.starts_with('h'))
        .filter(|row| row.counts.is_some())
        .max_by_key(|row| row.counts.expect("library rows carry counts").instances_raw)
        .expect("the table carries library rows")
}

#[test]
fn lemma_counts_by_class_follow_the_table_relation() {
    let table = table::load_table().expect("the reference table reads");
    let rows = admitted(&table.rows);
    assert_eq!(rows.len(), 33, "the admitted rows");
    for row in rows {
        let counts = row.counts.expect("admitted rows carry counts");
        let (mut loaded, shape) = load_and_admit(row);
        let result = reduce(
            &mut loaded.problem.context,
            &shape,
            &ArrayBudget::default(),
            &control(),
        )
        .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", row.name));
        assert_eq!(
            result.instances, shape.instances,
            "{}: the instance count",
            row.name
        );
        assert_eq!(
            result.lemmas.len() as u64,
            result.instances,
            "{}: the emitted lemma count",
            row.name
        );
        let (extensionality, same_index, other_index) = count_by_class(&result);
        let witnesses = result.witnesses.len() as u64;
        // same-index instances agree on every row: both sides count the read-over-write of a
        // store at its own index in this class.
        assert_eq!(
            same_index,
            crate_count(CrateClass::SameIndex, &counts),
            "{}: the same-index count",
            row.name
        );
        if counts.defs == 0 {
            // The reference skips each store's own index term in the other-index class;
            // extensionality and witnesses agree.
            assert_eq!(
                other_index, counts.other,
                "{}: the other-index count",
                row.name
            );
            assert_eq!(
                extensionality,
                crate_count(CrateClass::Extensionality, &counts),
                "{}: the extensionality count",
                row.name
            );
            assert_eq!(
                witnesses,
                crate_count(CrateClass::Witnesses, &counts),
                "{}: the witness count",
                row.name
            );
        } else {
            // Expanded input: 28 stores, 8 index terms, 1 witness; other-index instances
            // number 28 * (8 + 1 - 1) = 224. The reference's definition names add 28 * 12
            // store/witness pairs and 12 extensionality pairs (348 total instances).
            assert!(
                other_index <= counts.other,
                "{}: the other-index count exceeds the table",
                row.name
            );
            assert!(
                extensionality <= counts.ext,
                "{}: the extensionality count exceeds the table",
                row.name
            );
            assert!(
                witnesses <= counts.witnesses,
                "{}: the witness count exceeds the table",
                row.name
            );
            assert_eq!(
                other_index, 224,
                "{}: the other-index count moved",
                row.name
            );
            assert_eq!(
                extensionality, 1,
                "{}: the extensionality count moved",
                row.name
            );
            assert_eq!(witnesses, 1, "{}: the witness count moved", row.name);
        }
    }
}

#[test]
fn the_checked_qf_uf_answers_the_table_status() {
    let table = table::load_table().expect("the reference table reads");
    let rows = admitted(&table.rows);
    assert_eq!(rows.len(), 33, "the admitted rows");
    let mut sat = 0;
    let mut unsat = 0;
    for row in rows {
        let (mut loaded, shape) = load_and_admit(row);
        let result = reduce(
            &mut loaded.problem.context,
            &shape,
            &ArrayBudget::default(),
            &control(),
        )
        .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", row.name));
        let mut roots = loaded.problem.assertions.clone();
        roots.extend(result.lemmas.iter().map(|lemma| lemma.term));
        let answered = decide(&loaded.problem.context, &roots);
        let expected = row.cvc5 == SolverStatus::Sat;
        assert_eq!(
            answered, expected,
            "{}: the checked QF_UF answers the table's status",
            row.name
        );
        if expected {
            sat += 1;
        } else {
            unsat += 1;
        }
    }
    assert_eq!((sat, unsat), (20, 13), "the admitted rows split");
}

#[test]
fn the_largest_library_row_stays_inside_the_default_bound_and_nothing_partial_over_it() {
    let table = table::load_table().expect("the reference table reads");
    let row = largest_library_row(&table.rows);
    let table_instances = row.counts.expect("library rows carry counts").instances_raw;
    assert!(
        table_instances < DEFAULT_LEMMA_BOUND,
        "{}: the largest library row is inside the default bound",
        row.name
    );
    let (mut loaded, shape) = load_and_admit(row);
    let result = reduce(
        &mut loaded.problem.context,
        &shape,
        &ArrayBudget::default(),
        &control(),
    )
    .unwrap_or_else(|refusal| {
        panic!(
            "{}: the default bound refused the largest row: {refusal:?}",
            row.name
        )
    });
    let crate_instances = result.instances;
    assert!(
        crate_instances <= table_instances,
        "{}: the largest row's crate instance count exceeds the table",
        row.name
    );
    // Expanded input: 28 + 28 * (8 + 1 - 1) + 1 = 253; the reference's definition
    // names add 28 * 12 store/witness pairs and 12 extensionality pairs (348).
    assert_eq!(
        crate_instances, 253,
        "{}: the largest row's crate instance count moved (the one definition row, pinned)",
        row.name
    );

    let (mut loaded, shape) = load_and_admit(row);
    let budget = ArrayBudget {
        lemmas: crate_instances - 1,
        ..ArrayBudget::default()
    };
    let refusal = match reduce(&mut loaded.problem.context, &shape, &budget, &control()) {
        Err(refusal) => refusal,
        Ok(_) => panic!("{}: nothing was refused over the bound", row.name),
    };
    assert_eq!(
        refusal,
        ArrayRefusal::Incomplete {
            bound: ArrayBound::Lemmas,
            operation: ArrayOperation::InstanceCount,
        },
        "{}: over the bound the refusal names the lemma bound",
        row.name
    );
}
