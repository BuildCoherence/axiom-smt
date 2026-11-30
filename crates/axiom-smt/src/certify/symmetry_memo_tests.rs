use super::*;
use crate::certify::schema::FreshTermId;
use crate::session::Session;
use std::cell::Cell;

std::thread_local! {
    static USING_PREVIOUS: Cell<bool> = const { Cell::new(false) };
}

pub(super) fn using_previous() -> bool {
    USING_PREVIOUS.with(Cell::get)
}

struct ReferenceGuard(bool);

impl Drop for ReferenceGuard {
    fn drop(&mut self) {
        USING_PREVIOUS.with(|previous| previous.set(self.0));
    }
}

pub(super) fn assert_same_outcome(
    run: impl Fn() -> crate::certify::CertificateOutcome,
) -> crate::certify::CertificateOutcome {
    use crate::certify::CertificateOutcome;
    let guard = ReferenceGuard(USING_PREVIOUS.with(|previous| previous.replace(true)));
    let previous = run();
    drop(guard);
    let current = run();
    match (&previous, &current) {
        (CertificateOutcome::Accepted(_), CertificateOutcome::Accepted(_)) => {}
        _ => assert_eq!(current, previous),
    }
    current
}

fn reference(index: u32) -> TermRef {
    TermRef::Fresh(FreshTermId::new(index))
}

#[test]
fn canonical_scratch_starts_with_empty_frontier_state() {
    let scratch = QfUfOrbitCanonicalScratchV1::<std::vec::IntoIter<TermRef>>::default();
    assert!(scratch.frontiers.is_empty());
    assert!(scratch.frontier_seen.is_empty());
    assert_eq!(scratch.frontier_generation, 0);
    assert_eq!(scratch.frontier_leaf_count, 0);
}

#[test]
fn associative_frontiers_reuse_ordered_leaves_at_the_current_offset() {
    let session = Session::new();
    let reads = Cell::new(0);
    let term = |reference| {
        reads.set(reads.get() + 1);
        let (operator, arguments) = match reference {
            r if r == self::reference(0) => {
                (Operator::Or, vec![self::reference(1), self::reference(2)])
            }
            r if r == self::reference(1) => {
                (Operator::Or, vec![self::reference(3), self::reference(4)])
            }
            r if r == self::reference(2) => {
                (Operator::And, vec![self::reference(3), self::reference(4)])
            }
            r if r == self::reference(3) => (Operator::BoolConst(false), vec![]),
            r if r == self::reference(4) => (Operator::BoolConst(true), vec![]),
            r if r == self::reference(5) => {
                (Operator::Or, vec![self::reference(4), self::reference(3)])
            }
            _ => return None,
        };
        Some(OrbitTerm {
            operator,
            sort: session.bool_sort(),
            arguments: arguments.into_iter(),
        })
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    scratch.frontier_arguments.push(reference(5));
    let start = associative_leaves(reference(0), Operator::Or, &term, &mut scratch).unwrap();
    assert_eq!(start, 1);
    assert_eq!(
        scratch.frontier_arguments,
        [reference(5), reference(2), reference(4), reference(3)]
    );
    scratch.frontier_arguments.truncate(start);
    let before = reads.get();
    let start = associative_leaves(reference(0), Operator::Or, &term, &mut scratch).unwrap();
    assert_eq!(start, 1);
    assert_eq!(reads.get(), before);
    assert_eq!(
        scratch.frontier_arguments,
        [reference(5), reference(2), reference(4), reference(3)]
    );
    scratch.frontier_arguments.truncate(start);
    associative_leaves(reference(5), Operator::Or, &term, &mut scratch).unwrap();
    assert_eq!(
        &scratch.frontier_arguments[start..],
        [reference(3), reference(4)]
    );
    scratch.frontier_arguments.truncate(start);
    associative_leaves(reference(0), Operator::And, &term, &mut scratch).unwrap();
    assert_eq!(&scratch.frontier_arguments[start..], [reference(0)]);
}

#[test]
fn associative_frontier_failures_are_rechecked() {
    let session = Session::new();
    let reads = Cell::new(0);
    let term = |current| {
        reads.set(reads.get() + 1);
        (current == reference(0)).then(|| OrbitTerm {
            operator: Operator::Or,
            sort: session.bool_sort(),
            arguments: vec![reference(1)].into_iter(),
        })
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    for (root, error) in [
        (
            reference(0),
            CertificateError::UnsupportedQfUfOrbitCanonicalFormV1,
        ),
        (reference(2), CertificateError::InvalidSymmetryWitness),
    ] {
        for _ in 0..2 {
            let before = reads.get();
            assert_eq!(
                associative_leaves(root, Operator::Or, &term, &mut scratch),
                Err(error)
            );
            assert_eq!(reads.get(), before + 1);
        }
    }
}

#[test]
fn retained_associative_frontiers_are_bounded_by_the_source_graph() {
    let session = Session::new();
    let depth = 128u32;
    let term = |current| {
        let (operator, arguments) = if current == reference(0) {
            (Operator::BoolConst(false), vec![])
        } else {
            let TermRef::Fresh(id) = current else {
                return None;
            };
            let index = id.index();
            if index > 2 * depth {
                return None;
            }
            if index % 2 == 1 {
                (
                    Operator::Or,
                    vec![reference(index.saturating_sub(2)), reference(0)],
                )
            } else {
                (
                    Operator::And,
                    vec![reference(index - 2), reference(index - 1)],
                )
            }
        };
        Some(OrbitTerm {
            operator,
            sort: session.bool_sort(),
            arguments: arguments.into_iter(),
        })
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    for level in 1..=depth {
        scratch.frontier_arguments.clear();
        associative_leaves(reference(2 * level), Operator::And, &term, &mut scratch).unwrap();
        let expected = (1..=level)
            .rev()
            .map(|level| reference(2 * level - 1))
            .chain([reference(0)])
            .collect::<Vec<_>>();
        assert_eq!(scratch.frontier_arguments, expected);
        let retained = scratch.frontiers.values().map(Vec::len).sum::<usize>();
        assert!(
            retained <= (2 * depth + 1) as usize,
            "retained {retained} leaves"
        );
    }
}

#[test]
fn frontier_budget_misses_keep_traversing_shared_sources() {
    let session = Session::new();
    let reads = Cell::new(0);
    let term = |current| {
        reads.set(reads.get() + 1);
        let (operator, arguments) = if [reference(0), reference(3), reference(4)].contains(&current)
        {
            (Operator::Or, vec![reference(1), reference(2), reference(1)])
        } else {
            (Operator::BoolConst(true), vec![])
        };
        Some(OrbitTerm {
            operator,
            sort: session.bool_sort(),
            arguments: arguments.into_iter(),
        })
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    for root in [reference(0), reference(3), reference(4), reference(4)] {
        scratch.frontier_arguments.clear();
        let before = reads.get();
        associative_leaves(root, Operator::Or, &term, &mut scratch).unwrap();
        assert_eq!(scratch.frontier_arguments, [reference(1), reference(2)]);
        assert_eq!(reads.get(), before + 3);
    }
    assert_eq!(scratch.frontier_leaf_count, 4);
    assert_eq!(scratch.frontier_seen.len(), 5);
    assert!(!scratch
        .frontiers
        .contains_key(&(reference(4), Operator::Or)));
    scratch.frontier_arguments.clear();
    let before = reads.get();
    associative_leaves(reference(0), Operator::Or, &term, &mut scratch).unwrap();
    assert_eq!(reads.get(), before);
    assert_eq!(scratch.frontier_leaf_count, 4);
}

#[test]
fn frontier_generation_wrap_discards_marks_and_cached_leaves() {
    let session = Session::new();
    let term = |current| {
        let (operator, arguments) = if current == reference(3) {
            (Operator::Or, vec![reference(1), reference(2)])
        } else {
            (Operator::BoolConst(true), vec![])
        };
        Some(OrbitTerm {
            operator,
            sort: session.bool_sort(),
            arguments: arguments.into_iter(),
        })
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1 {
        frontier_generation: usize::MAX,
        frontier_leaf_count: 2,
        ..QfUfOrbitCanonicalScratchV1::default()
    };
    scratch.frontier_seen.insert(reference(1), 1);
    scratch.frontiers.insert(
        (reference(0), Operator::Or),
        vec![reference(1), reference(2)],
    );
    scratch.frontier_arguments.push(reference(9));
    assert_eq!(
        associative_leaves(reference(3), Operator::Or, &term, &mut scratch),
        Ok(1)
    );
    assert_eq!(
        scratch.frontier_arguments,
        [reference(9), reference(2), reference(1)]
    );
    assert_eq!(scratch.frontier_generation, 1);
    assert_eq!(scratch.frontier_seen.len(), 3);
    assert_eq!(scratch.frontier_leaf_count, 2);
    assert_eq!(scratch.frontiers.len(), 1);
    assert!(!scratch
        .frontiers
        .contains_key(&(reference(0), Operator::Or)));
}

#[test]
fn tagged_invariance_does_not_carry_source_frontiers_between_term_views() {
    let session = Session::new();
    let bool_sort = session.bool_sort();
    let term = |arity: usize| {
        move |current| {
            let (operator, arguments) = if current == reference(0) {
                (Operator::Or, vec![reference(1); arity])
            } else {
                (Operator::BoolConst(false), vec![])
            };
            Some(OrbitTerm {
                operator,
                sort: bool_sort,
                arguments: arguments.into_iter(),
            })
        }
    };
    assert_eq!(
        check_tagged_invariance(&[reference(0)], &[], &[], &[], &[], &term(2)),
        Ok(())
    );
    assert_eq!(
        check_tagged_invariance(&[reference(0)], &[], &[], &[], &[], &term(1)),
        Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
    );
}

#[test]
fn generated_restrictions_preserve_acceptance_and_first_errors() {
    use super::orbit_normal_verify_tests::{captured, constant, Random, Stream};
    use crate::certify::{
        CertificateOutcome, CertificateRule, CertificateSink, InputOccurrence,
        QfUfOrbitPermutationV1,
    };

    let mut random = Random(0x0ab1_7a4e);
    let (mut accepted, mut refused) = (0, 0);
    for case in 0..400 {
        let count = 2 + random.below(4);
        let mut script = String::from(
            "(declare-sort U 0)(declare-const x U)(declare-const z U)(declare-fun p (U) Bool)",
        );
        for index in 0..count {
            script.push_str(&format!("(declare-const a{index} U)"));
        }
        script.push_str("(assert (or");
        for index in 0..count {
            script.push_str(&format!(" (= x a{index})"));
        }
        script.push_str("))(assert (= z z))(assert (and");
        let included = if case % 4 == 3 { count - 1 } else { count };
        for index in 0..included {
            script.push_str(&match random.below(3) {
                0 => format!(" (p a{index})"),
                1 => format!(" (and (p a{index}) (p a{index}))"),
                _ => format!(" (= (p a{index}) true)"),
            });
        }
        if included == 1 {
            script.push_str(" true");
        }
        script.push_str("))");
        let (session, snapshot) = captured(&script);
        let members = (0..count)
            .map(|index| TermRef::Original(constant(&session, &snapshot, &format!("a{index}"))))
            .collect::<Vec<_>>();
        let candidate = TermRef::Original(constant(&session, &snapshot, "x"));
        let mut transposition = members.clone();
        transposition.swap(0, 1);
        if case % 4 == 1 {
            transposition[0] = members[0];
        }
        let cycle = (0..count)
            .map(|index| members[(index + count - 1) % count])
            .collect::<Vec<_>>();
        let fresh = if case % 4 == 2 {
            TermRef::Original(constant(&session, &snapshot, "z"))
        } else {
            members[0]
        };
        let outcome = assert_same_outcome(|| {
            let mut stream = Stream::new(&snapshot);
            let range = &snapshot.assertions()[0];
            let root = stream.builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(range.id),
                term: TermRef::Original(range.term),
            });
            let CertificateOutcome::Accepted(premise) = stream.checker.submit(root) else {
                panic!("range root rejected");
            };
            let equality = stream.fresh(
                snapshot.bool_sort(),
                Operator::Equal,
                vec![candidate, members[0]],
            );
            let block = stream.builder.begin_qf_uf_orbit_block_v1();
            let step = stream.builder.qf_uf_orbit_restriction_v1(
                block,
                0,
                QfUfOrbitPermutationV1 {
                    members: members.clone().into(),
                    transposition: transposition.clone().into(),
                    cycle: cycle.clone().into(),
                },
                premise,
                candidate,
                fresh,
                vec![Literal::positive(AtomRef::Term(equality))].into_boxed_slice(),
            );
            stream.checker.submit(step)
        });
        if case % 4 == 0 {
            assert!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                "case {case}: {outcome:?}\n{script}"
            );
            accepted += 1;
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
                "case {case}: {script}"
            );
            refused += 1;
        }
    }
    assert_eq!((accepted, refused), (100, 300));
}

#[test]
fn dense_canonical_memo_keeps_full_term_identities_and_values() {
    use crate::term::Term;
    let original = |context, generation, incarnation, index| {
        TermRef::Original(Term::from_identity_key((
            context,
            generation,
            incarnation,
            index,
        )))
    };
    let keys = [
        original(1, 2, 3, 0),
        original(2, 2, 3, 0),
        original(1, 3, 3, 0),
        original(1, 2, 4, 0),
        reference(0),
        original(1, 2, 3, u32::MAX),
        reference(u32::MAX),
        original(u64::MAX, u64::MAX, u64::MAX, 0),
    ];
    let mut memo = QfUfOrbitDenseMemoV1::default();
    for (index, key) in keys.into_iter().enumerate() {
        assert_eq!(memo.get(&key), None);
        assert_eq!(memo.insert(key, index), None);
    }
    for (index, key) in keys.into_iter().enumerate().rev() {
        assert_eq!(memo.get(&key), Some(&index));
        assert_eq!(memo.insert(key, usize::MAX - index), Some(index));
        assert_eq!(memo.get(&key), Some(&(usize::MAX - index)));
    }
    assert_eq!(memo.len(), keys.len());
    assert!(memo.dense.len() <= QfUfOrbitDenseMemoV1::INITIAL_SLOTS);
    assert_eq!(memo.snapshot().len(), keys.len());
    memo.clear();
    for key in keys {
        assert!(!memo.contains_key(&key));
    }
    for (index, key) in keys.into_iter().enumerate().rev() {
        assert_eq!(memo.insert(key, index), None);
    }
    assert_eq!(memo.len(), keys.len());
    assert_eq!(memo.snapshot().len(), keys.len());
}

#[test]
fn dense_canonical_memo_migrates_sparse_entries_without_stale_values() {
    let mut memo = QfUfOrbitDenseMemoV1::default();
    let sparse = reference((QfUfOrbitDenseMemoV1::INITIAL_SLOTS / 2) as u32);
    assert_eq!(memo.insert(sparse, 11), None);
    assert_eq!(memo.insert(reference(0), 13), None);
    assert_eq!(memo.insert(sparse, 17), Some(11));
    assert_eq!(memo.get(&sparse), Some(&17));
    assert_eq!(memo.insert(sparse, 19), Some(17));
    assert_eq!(memo.get(&sparse), Some(&19));
    assert_eq!(memo.get(&reference(0)), Some(&13));
    assert_eq!(memo.len(), 2);
    assert_eq!(memo.snapshot().len(), 2);
}

#[test]
fn dense_canonical_memo_matches_hash_map_through_updates_and_clears() {
    use crate::term::Term;
    let mut memo = QfUfOrbitDenseMemoV1::default();
    let mut expected = HashMap::default();
    let mut random = super::orbit_normal_verify_tests::Random(0x0de0_5e00);
    for iteration in 0..4000 {
        let index = if iteration % 7 == 0 {
            u32::MAX - random.below(8) as u32
        } else {
            random.below(1024) as u32
        };
        let key = if random.below(2) == 0 {
            reference(index)
        } else {
            TermRef::Original(Term::from_identity_key((
                random.below(3) as u64,
                random.below(3) as u64,
                random.below(3) as u64,
                index,
            )))
        };
        assert_eq!(memo.get(&key), expected.get(&key));
        assert_eq!(memo.insert(key, iteration), expected.insert(key, iteration));
        assert_eq!(memo.len(), expected.len());
        if iteration % 97 == 0 {
            assert_eq!(memo.snapshot(), expected);
            memo.clear();
            expected.clear();
        }
    }
    assert_eq!(memo.snapshot(), expected);
}
