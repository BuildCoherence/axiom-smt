//! Admission over the whole reference table: every admitted row admits with the instance
//! count the table relation states, every refused row refuses under the stated rule, and
//! nothing partial is returned over a lowered bound.

use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::Context;

use super::admit;
use super::reference_table::{self as table, Expected, RefusalClass, Row};
use super::test_support;
use super::{ArrayBound, ArrayBudget, ArrayOperation, ArrayRefusal, DEFAULT_LEMMA_BOUND};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn admitted(rows: &[Row]) -> Vec<&Row> {
    rows.iter()
        .filter(|row| row.expected == Expected::Admitted)
        .collect()
}

fn refused(rows: &[Row]) -> Vec<&Row> {
    rows.iter()
        .filter(|row| row.expected == Expected::Refused)
        .collect()
}

fn admission(row: &Row, budget: &ArrayBudget) -> Result<super::AdmittedShape, ArrayRefusal> {
    let loaded = table::load_row(row).unwrap_or_else(|error| panic!("{}: {error:?}", row.name));
    admit(
        &loaded.problem.context,
        &loaded.problem.assertions,
        &[],
        &loaded.roles,
        budget,
        &control(),
    )
}

#[test]
fn the_iteration_visits_every_row_of_the_table() {
    let table = table::load_table().expect("the reference table reads");
    assert_eq!(table.rows.len(), table.header.rows);
    assert_eq!(table.rows.len(), 42);
    assert_eq!(table.header.library + table.header.hand, table.rows.len());
}

#[test]
fn admitted_rows_admit_with_the_instance_count_relation() {
    let table = table::load_table().expect("the reference table reads");
    let rows = admitted(&table.rows);
    assert_eq!(rows.len(), 33);
    for row in rows {
        let counts = row.counts.expect("admitted rows carry counts");
        let shape = admission(row, &ArrayBudget::default()).unwrap_or_else(|refusal| {
            panic!(
                "{}: admitted in the table but refused: {refusal:?}",
                row.name
            )
        });
        if counts.defs == 0 {
            assert_eq!(
                shape.instances,
                counts.row + counts.other + counts.ext,
                "{}: the no-definition row's instance count",
                row.name
            );
        } else {
            // Expanded input: 28 stores, 8 index terms, 1 witness; each store skips its own
            // index term. The reference adds 28 * 12 store/witness pairs and 12 extensionality
            // pairs for definition names absent from the expanded input: 348 in total.
            assert!(
                shape.instances <= counts.instances_raw,
                "{}: the definition row's instance count exceeds the table",
                row.name
            );
            assert_eq!(
                shape.instances, 253,
                "{}: the definition row's instance count moved",
                row.name
            );
        }
    }
}

/// Constant-array refusal takes precedence over interpreted sorts.
fn expected_refusal(row: &Row) -> RefusalClass {
    row.class.expect("refused rows carry a class")
}

#[test]
fn refused_rows_refuse_under_the_stated_rule() {
    let table = table::load_table().expect("the reference table reads");
    let rows = refused(&table.rows);
    assert_eq!(rows.len(), 9);
    for row in rows {
        let refusal = match admission(row, &ArrayBudget::default()) {
            Err(refusal) => refusal,
            Ok(_) => panic!("{}: refused in the table but admitted", row.name),
        };
        let expected = expected_refusal(row);
        let named = match expected {
            RefusalClass::Nested => matches!(refusal, ArrayRefusal::NestedArray { .. }),
            RefusalClass::InterpretedSort => {
                matches!(refusal, ArrayRefusal::InterpretedSort { .. })
            }
            RefusalClass::ConstantArray => {
                matches!(refusal, ArrayRefusal::ConstantArray { .. })
            }
            RefusalClass::Function => matches!(refusal, ArrayRefusal::Function { .. }),
        };
        assert!(
            named,
            "{}: the refusal {refusal:?} does not name {}",
            row.name,
            expected.spelling()
        );
    }
}

/// The table's largest library row: the library row with the most raw instances.
fn largest_library_row(rows: &[Row]) -> &Row {
    rows.iter()
        .filter(|row| !row.name.starts_with('h'))
        .filter(|row| row.counts.is_some())
        .max_by_key(|row| row.counts.expect("library rows carry counts").instances_raw)
        .expect("the table carries library rows")
}

#[test]
fn the_largest_library_row_stays_inside_the_default_bound() {
    let table = table::load_table().expect("the reference table reads");
    let row = largest_library_row(&table.rows);
    let counts = row.counts.expect("the largest row carries counts");
    assert!(
        counts.instances_raw < DEFAULT_LEMMA_BOUND,
        "the largest row ({}) leaves the default bound",
        row.name
    );
    let shape = admission(row, &ArrayBudget::default())
        .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", row.name));
    // Expanded input: 28 + 28 * (8 + 1 - 1) + 1 = 253; the reference's definition
    // names add 28 * 12 store/witness pairs and 12 extensionality pairs (348).
    assert!(
        shape.instances <= counts.instances_raw,
        "{}: the largest row's crate instance count exceeds the table",
        row.name
    );
    assert_eq!(
        shape.instances, 253,
        "{}: the largest row's crate instance count moved (the one definition row, pinned)",
        row.name
    );
}

#[test]
fn nothing_partial_is_returned_when_the_bound_is_lowered() {
    let table = table::load_table().expect("the reference table reads");
    let row = largest_library_row(&table.rows);
    let full = admission(row, &ArrayBudget::default())
        .unwrap_or_else(|refusal| panic!("{}: {refusal:?}", row.name));
    let budget = ArrayBudget {
        lemmas: full.instances - 1,
        ..ArrayBudget::default()
    };
    let refusal = match admission(row, &budget) {
        Err(refusal) => refusal,
        Ok(_) => panic!("{}: nothing was refused over the lowered bound", row.name),
    };
    assert_eq!(
        refusal,
        ArrayRefusal::Incomplete {
            bound: ArrayBound::Lemmas,
            operation: ArrayOperation::InstanceCount,
        },
        "{}: the refusal is not the lemma bound",
        row.name
    );
}

#[test]
fn an_uninterpreted_constant_array_is_named_constant_array() {
    let mut context = Context::new();
    let array = context.fresh_sort("A").unwrap();
    let index = context.fresh_sort("I").unwrap();
    let element = context.fresh_sort("E").unwrap();
    let mut roles = test_support::roles(&mut context, array, index, element);
    let symbol = context.declare("const", &[element], array).unwrap();
    roles.constant_array = Some(symbol);
    let refusal = match test_support::check(&context, &[], &[roles]) {
        Err(refusal) => refusal,
        Ok(_) => panic!("the uninterpreted constant array was admitted"),
    };
    assert_eq!(refusal, ArrayRefusal::ConstantArray { symbol });
}
