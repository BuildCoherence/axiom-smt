#[test]
fn partition_lookup_preserves_term_keys_and_class_labels() {
    let absent = terms(1);
    let terms = terms(9);
    let classes: PartitionClasses = terms
        .iter()
        .enumerate()
        .rev()
        .map(|(index, &term)| (term, 30 - index))
        .collect();
    assert_eq!(classes.len(), terms.len());
    assert!(classes.keys().copied().eq(terms.iter().copied()));
    for (index, term) in terms.iter().enumerate() {
        assert_eq!(classes.get(term), Some(&(30 - index)));
    }
    assert_eq!(classes.get(&absent[0]), None);
    assert!(EqualityPartition::class(&[terms[0], terms[0]])
        .classes
        .is_empty());
}

#[test]
fn partition_scratch_keeps_disjoint_input_classes_disjoint() {
    let terms = terms(6);
    let first = EqualityPartition::class(&terms[0..2]);
    let second = EqualityPartition::class(&terms[2..4]);
    let third = EqualityPartition::class(&terms[4..6]);
    let empty = EqualityPartition::default();
    let mut scratch = PartitionScratch::default();
    for _ in 0..3 {
        let joined =
            EqualityPartition::closure_all([&first, &second, &third], &mut scratch, None).unwrap();
        let actual = relation(&joined, &terms);
        for (left, row) in actual.iter().enumerate() {
            for (right, &equal) in row.iter().enumerate() {
                assert_eq!(equal, left / 2 == right / 2);
            }
        }
        assert!(EqualityPartition::closure_all([&empty], &mut scratch, None)
            .unwrap()
            .classes
            .is_empty());
        assert_eq!(
            relation(
                &EqualityPartition::closure_all([&empty, &second], &mut scratch, None).unwrap(),
                &terms
            ),
            relation(&second, &terms)
        );
        first.common(&empty, &mut scratch, None).unwrap();
        first.common(&first, &mut scratch, None).unwrap();
    }
    let polls = Rc::new(Cell::new(0));
    let control = stopping_control(polls, 8);
    assert!(EqualityPartition::closure_all(
        [&first, &second, &third],
        &mut scratch,
        Some(&control)
    )
    .is_err());
    let joined = EqualityPartition::closure_all([&second, &third], &mut scratch, None).unwrap();
    assert_eq!(joined.classes.get(&terms[0]), None);
    assert_ne!(joined.classes.get(&terms[2]), joined.classes.get(&terms[4]));
}

#[test]
fn partition_repeated_merges_update_classes_without_duplicate_terms() {
    let terms = terms(7);
    let first = EqualityPartition::class(&terms[0..2]);
    let second = EqualityPartition::class(&terms[1..3]);
    let third = EqualityPartition::class(&terms[3..5]);
    let mut scratch = PartitionScratch::default();
    let joined =
        EqualityPartition::closure_all([&first, &second, &first, &third], &mut scratch, None)
            .unwrap();
    assert_eq!(joined.classes.len(), 5);
    assert!(joined
        .classes
        .keys()
        .copied()
        .eq(terms[..5].iter().copied()));
    assert_eq!(joined.classes.get(&terms[0]), joined.classes.get(&terms[2]));
    assert_ne!(joined.classes.get(&terms[0]), joined.classes.get(&terms[3]));
    let bridge = EqualityPartition::class(&terms[2..4]);
    let updated = EqualityPartition::closure_all([&joined, &bridge], &mut scratch, None).unwrap();
    assert_eq!(updated.classes.len(), 5);
    assert!(updated.classes.values().all(|class| class == &0));
    let common = updated.common(&joined, &mut scratch, None).unwrap();
    assert_eq!(relation(&common, &terms), relation(&joined, &terms));
    assert_eq!(common.classes.len(), 5);
    assert!(common
        .classes
        .keys()
        .copied()
        .eq(terms[..5].iter().copied()));
    assert_eq!(
        common.classes.values().copied().collect::<Vec<_>>(),
        [0, 0, 0, 1, 1]
    );
}

#[test]
fn partition_intersection_omits_singletons_and_preserves_both_argument_orders() {
    let terms = terms(8);
    let left = EqualityPartition {
        classes: Rc::new(
            terms[..7]
                .iter()
                .enumerate()
                .rev()
                .map(|(index, &term)| (term, index / 3))
                .collect(),
        ),
    };
    let right = EqualityPartition {
        classes: Rc::new(
            [(terms[0], 8), (terms[1], 8), (terms[2], 9), (terms[3], 9)]
                .into_iter()
                .collect(),
        ),
    };
    let mut scratch = PartitionScratch::default();
    for (a, b) in [(&left, &right), (&right, &left)] {
        let common = a.common(b, &mut scratch, None).unwrap();
        assert_eq!(common.classes.len(), 2);
        assert!(common
            .classes
            .keys()
            .copied()
            .eq(terms[..2].iter().copied()));
        assert_eq!(
            relation(&common, &terms),
            meet(&relation(a, &terms), &relation(b, &terms))
        );
    }
}

#[test]
fn partition_anchors_grow_for_each_new_class_label() {
    let terms = terms(6);
    let first = EqualityPartition {
        classes: Rc::new(
            [(terms[0], 0), (terms[1], 0), (terms[2], 1), (terms[3], 1)]
                .into_iter()
                .collect(),
        ),
    };
    let second = EqualityPartition {
        classes: Rc::new([(terms[4], 17), (terms[5], 17)].into_iter().collect()),
    };
    let mut scratch = PartitionScratch::default();
    let joined = EqualityPartition::closure_all([&first, &second], &mut scratch, None).unwrap();
    assert_eq!(scratch.anchors.len(), 18);
    assert!(scratch.anchors[..17].iter().all(Option::is_none));
    assert_eq!(scratch.anchors[17], Some(4));
    for (left, row) in relation(&joined, &terms).iter().enumerate() {
        for (right, &equal) in row.iter().enumerate() {
            assert_eq!(equal, left / 2 == right / 2);
        }
    }
}

#[test]
fn partition_class_collection_matches_map_updates() {
    let terms = terms(64);
    let mut entries = Vec::new();
    for round in 0..5 {
        for index in 0..terms.len() {
            let key = (index * 17 + round * 13) % terms.len();
            entries.push((terms[key], round * terms.len() + index));
        }
    }
    let expected: std::collections::HashMap<_, _> = entries.iter().copied().collect();
    let classes: PartitionClasses = entries.into_iter().collect();
    assert_eq!(classes.len(), expected.len());
    assert!(classes.keys().copied().eq(terms.iter().copied()));
    for term in &terms {
        assert_eq!(classes.get(term), expected.get(term));
    }
}
