use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

#[test]
fn rows_preserve_order_empty_duplicates_and_arbitrary_literals() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, usize::MAX).unwrap();
    let expected = vec![vec![], vec![u32::MAX, 0, 7, 7, 2], vec![], vec![7], vec![7]];
    let mut clauses = Clauses::with_capacity(expected.len(), 7, &work).unwrap();
    for row in &expected {
        clauses.append(row, &mut work).unwrap();
    }
    assert_eq!(clauses.to_vec(), expected);
    assert_eq!(clauses.literal_count(), 7);
    assert_eq!(clauses.get(clauses.len()), None);
    let mut rows = clauses.iter();
    assert_eq!(rows.next(), Some([].as_slice()));
    assert_eq!(rows.next_back(), Some([7].as_slice()));
    assert_eq!(rows.len(), 3);
    assert_eq!(
        rows.collect::<Vec<_>>(),
        vec![expected[1].as_slice(), &[], &[7]]
    );
    assert!(Clauses::<u32>::default().is_empty());
}

#[test]
fn snapshots_share_storage_and_detach_before_append_or_truncation() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, usize::MAX).unwrap();
    let original: Clauses<u32> = vec![vec![1, 2], vec![], vec![3]].into();
    let mut changed = original.clone();
    assert!(Arc::ptr_eq(&original.storage, &changed.storage));
    changed.append(&[4, 5], &mut work).unwrap();
    assert_eq!(
        changed.to_vec(),
        vec![vec![1, 2], vec![], vec![3], vec![4, 5]]
    );
    assert_eq!(original.to_vec(), vec![vec![1, 2], vec![], vec![3]]);
    let mut shortened = original.clone();
    shortened.truncate(2);
    assert_eq!(shortened.to_vec(), vec![vec![1, 2], vec![]]);
    assert_eq!(shortened.literal_count(), 2);
    shortened.truncate(0);
    assert!(shortened.is_empty());
    assert_eq!(original.literal_count(), 3);
    changed[0][0] = 9;
    assert_eq!(original[0], [1, 2]);
}

#[test]
fn mapped_append_preserves_order_and_checks_work() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 100).unwrap();
    let mut clauses = Clauses::with_capacity(2, 4, &work).unwrap();
    let writer = clauses.writer(&mut work).unwrap();
    writer
        .append_mapped(&[3u32, 2, 1], |value| value * 2, &mut work)
        .unwrap();
    writer
        .append_mapped::<u32>(&[], |value| *value, &mut work)
        .unwrap();
    assert_eq!(clauses.to_vec(), vec![vec![6, 4, 2], vec![]]);
    assert_eq!(work.spent(), 3);
    let mut limited = Work::new(&control, 1).unwrap();
    assert!(matches!(
        clauses
            .writer(&mut limited)
            .unwrap()
            .append_mapped(&[1, 2], |value| *value, &mut limited),
        Err(WorkError::BudgetExceeded { .. })
    ));
    assert_eq!(clauses.literal_count(), 3);
    clauses.append(&[8], &mut work).unwrap();
    assert_eq!(clauses.to_vec(), vec![vec![6, 4, 2], vec![], vec![8]]);
}
