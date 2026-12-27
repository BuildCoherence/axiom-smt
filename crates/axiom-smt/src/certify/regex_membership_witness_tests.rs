use super::*;
use crate::query::{CancellationToken, CheckLimits};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}
fn word(points: &[u32]) -> Word {
    Word::from(points)
}
fn accepts(re: &Re, root: u32, points: &[u32], entries: Vec<Entry>) -> bool {
    verify(
        re,
        root,
        &word(points),
        &Witness { entries },
        &mut Meter { left: usize::MAX },
        &live(),
    )
    .unwrap()
}

#[test]
fn concatenation_evidence_checks_every_boundary_and_leaf() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let b = re.to_re(word(&[98])).unwrap();
    let root = re.concat(vec![a, b]).unwrap();
    assert!(accepts(
        &re,
        root,
        &[97, 98],
        vec![Entry::Concat(vec![0, 1, 2]), Entry::Leaf, Entry::Leaf]
    ));
    for cuts in [
        vec![1, 1, 2],
        vec![0, 1, 3],
        vec![0, 2, 1],
        vec![0, 2],
        vec![0, 0, 2],
    ] {
        assert!(!accepts(
            &re,
            root,
            &[97, 98],
            vec![Entry::Concat(cuts), Entry::Leaf, Entry::Leaf]
        ));
    }
    assert!(!accepts(
        &re,
        root,
        &[97, 99],
        vec![Entry::Concat(vec![0, 1, 2]), Entry::Leaf, Entry::Leaf]
    ));
}

#[test]
fn repeated_pieces_check_exact_counts_and_nullable_padding() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let root = re.loop_(a, 2.into(), 3.into()).unwrap();
    assert!(accepts(
        &re,
        root,
        &[97, 97],
        vec![Entry::Repeat(vec![0, 1, 2]), Entry::Leaf, Entry::Leaf]
    ));
    assert!(!accepts(
        &re,
        root,
        &[97],
        vec![Entry::Repeat(vec![0, 1]), Entry::Leaf]
    ));
    assert!(!accepts(
        &re,
        root,
        &[97, 97, 97, 97],
        vec![
            Entry::Repeat(vec![0, 1, 2, 3, 4]),
            Entry::Leaf,
            Entry::Leaf,
            Entry::Leaf,
            Entry::Leaf
        ]
    ));
    assert!(!accepts(
        &re,
        root,
        &[97],
        vec![Entry::Repeat(vec![0, 0, 1]), Entry::Empty, Entry::Leaf]
    ));
    let empty_range = re.loop_(a, 3.into(), 2.into()).unwrap();
    assert!(!accepts(
        &re,
        empty_range,
        &[97, 97],
        vec![Entry::Repeat(vec![0, 1, 2]), Entry::Leaf, Entry::Leaf]
    ));
    let nullable = re.opt(a).unwrap();
    let padded = re
        .loop_(
            nullable,
            ExactInteger::parse("10000000000000000000000000000000").unwrap(),
            ExactInteger::parse("10000000000000000000000000000001").unwrap(),
        )
        .unwrap();
    assert!(accepts(
        &re,
        padded,
        &[97],
        vec![Entry::Repeat(vec![0, 1]), Entry::Exact]
    ));
    let pow = re.pow(a, 2.into()).unwrap();
    assert!(!accepts(
        &re,
        pow,
        &[97],
        vec![Entry::Repeat(vec![0, 1]), Entry::Leaf]
    ));
}

#[test]
fn empty_evidence_uses_exact_boolean_nullability() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let all = re.all().unwrap();
    let not_a = re.comp(a).unwrap();
    let not_all = re.comp(all).unwrap();
    let diff = re.diff(all, a).unwrap();
    let empty = re.diff(all, all).unwrap();
    for root in [not_a, diff] {
        assert!(accepts(&re, root, &[], vec![Entry::Empty]));
    }
    for root in [not_all, empty] {
        assert!(!accepts(&re, root, &[], vec![Entry::Empty]));
    }
    let impossible = re.loop_(all, 2.into(), 1.into()).unwrap();
    assert!(!accepts(&re, impossible, &[], vec![Entry::Empty]));
    let zero = re.pow(a, 0.into()).unwrap();
    assert!(accepts(&re, zero, &[], vec![Entry::Empty]));
}

#[test]
fn union_and_intersection_evidence_cannot_omit_operands() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let b = re.to_re(word(&[98])).unwrap();
    let union = re.union(vec![a, b]).unwrap();
    assert!(!accepts(
        &re,
        union,
        &[97],
        vec![Entry::Union(2), Entry::Leaf]
    ));
    assert!(accepts(
        &re,
        union,
        &[97],
        vec![Entry::Union(0), Entry::Leaf]
    ));
    let inter = re.inter(vec![a, a]).unwrap();
    assert!(!accepts(&re, inter, &[97], vec![Entry::Inter, Entry::Leaf]));
    assert!(accepts(
        &re,
        inter,
        &[97],
        vec![Entry::Inter, Entry::Leaf, Entry::Leaf]
    ));
    let disjoint = re.inter(vec![a, b]).unwrap();
    assert!(!accepts(
        &re,
        disjoint,
        &[97],
        vec![Entry::Inter, Entry::Leaf, Entry::Leaf]
    ));
}

#[test]
fn range_evidence_uses_decoded_single_codepoints() {
    let mut re = Re::new();
    let astral = re.range(word(&[0x10000]), word(&[0x20000])).unwrap();
    assert!(accepts(&re, astral, &[0x1f600], vec![Entry::Leaf]));
    assert!(!accepts(
        &re,
        astral,
        &[0x1f600, 0x1f600],
        vec![Entry::Leaf]
    ));
    for (lo, hi) in [
        (vec![], vec![98]),
        (vec![97, 97], vec![98]),
        (vec![97], vec![]),
        (vec![98], vec![97]),
    ] {
        let root = re.range(word(&lo), word(&hi)).unwrap();
        assert!(!accepts(&re, root, &[97], vec![Entry::Leaf]));
    }
}

#[test]
fn an_intersection_can_need_more_than_its_longest_operand_minimum() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let all = re.all().unwrap();
    let prefix = re.concat(vec![a, all]).unwrap();
    let not_a = re.comp(a).unwrap();
    let longer = re.inter(vec![prefix, not_a]).unwrap();
    let repeat = re.pow(a, 128.into()).unwrap();
    let root = re.concat(vec![repeat, longer]).unwrap();
    let mut points = vec![97; 129];
    assert!(!re
        .produced_witness_verifies(root, &word(&points), &live())
        .unwrap());
    points.push(98);
    assert!(re
        .produced_witness_verifies(root, &word(&points), &live())
        .unwrap());
    points[128] = 98;
    assert!(!re
        .produced_witness_verifies(root, &word(&points), &live())
        .unwrap());
}

#[test]
fn long_counted_witnesses_are_bounded_and_exact_fallback_is_prepaid() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let root = re.pow(a, 5000.into()).unwrap();
    let input = word(&vec![97; 5000]);
    let run = re
        .membership_with_evidence(root, &input, RegexBudget::new(10_000_000), &live())
        .unwrap();
    assert!(run.member);
    assert!(run.work < 10_000_000);
    assert!(re
        .membership_with_evidence(root, &input, RegexBudget::new(run.work - 1), &live())
        .is_err());
    let wrong = word(&vec![98; 5000]);
    assert!(re
        .membership_with_evidence(root, &wrong, RegexBudget::new(10_000_000), &live())
        .is_err());
    let not_a = re.comp(a).unwrap();
    assert!(!accepts(&re, not_a, &[97], vec![Entry::Leaf]));
    assert!(!accepts(&re, not_a, &[97], vec![Entry::Exact]));
}

#[test]
fn deep_evidence_is_iterative_and_stops_cooperatively() {
    let mut re = Re::new();
    let mut root = re.to_re(word(&[97; 64])).unwrap();
    for _ in 0..4096 {
        root = re.union(vec![root, root]).unwrap();
    }
    assert!(
        re.membership_with_evidence(
            root,
            &word(&[97; 64]),
            RegexBudget::new(10_000_000),
            &live()
        )
        .unwrap()
        .member
    );
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    });
    assert!(matches!(
        re.membership_with_evidence(
            root,
            &word(&[97; 64]),
            RegexBudget::new(10_000_000),
            &stopped
        ),
        Err(RegexError::Stopped(_))
    ));
}

#[test]
fn structural_evidence_agrees_with_exact_membership_on_small_words() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let b = re.to_re(word(&[98])).unwrap();
    let union = re.union(vec![a, b]).unwrap();
    let star = re.star(union).unwrap();
    let root = re.concat(vec![star, b]).unwrap();
    for length in 1..=7 {
        for bits in 0..1usize << length {
            let points: Vec<u32> = (0..length)
                .map(|n| if bits >> n & 1 == 0 { 97 } else { 98 })
                .collect();
            let mut entries = vec![Entry::Concat(vec![0, length - 1, length])];
            if length == 1 {
                entries.push(Entry::Empty);
            } else {
                entries.push(Entry::Repeat((0..length).collect()));
                for &point in &points[..length - 1] {
                    entries.extend([Entry::Union(usize::from(point == 98)), Entry::Leaf]);
                }
            }
            entries.push(Entry::Leaf);
            let exact = re
                .membership(root, &word(&points), &RegexBudget::unbounded(), &live())
                .unwrap();
            assert_eq!(accepts(&re, root, &points, entries), exact);
        }
    }
}

#[test]
fn witness_metadata_is_prepaid_even_for_small_or_wide_tables() {
    let mut re = Re::new();
    for _ in 0..1000 {
        re.to_re(word(&[97])).unwrap();
    }
    let root = re.all().unwrap();
    assert!(re
        .membership_with_evidence(root, &word(&[]), RegexBudget::new(16), &live())
        .is_err());
    let mut re = Re::new();
    let empty = re.to_re(word(&[])).unwrap();
    let root = re.union(vec![empty; 100_000]).unwrap();
    assert!(re
        .membership_with_evidence(root, &word(&[97; 64]), RegexBudget::new(1000), &live())
        .is_err());
}

#[test]
fn each_exact_subword_prepays_its_big_integer_payloads() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let large = ExactInteger::parse(&"9".repeat(10_000)).unwrap();
    let root = re.loop_(a, 0.into(), large).unwrap();
    assert!(exact(
        &re,
        root,
        &word(&[97]),
        0..1,
        &mut Meter { left: 1000 },
        &live()
    )
    .is_err());
}

#[test]
fn literal_comparisons_and_forged_storage_are_prepaid() {
    let mut re = Re::new();
    let root = re.to_re(word(&vec![97; 5000])).unwrap();
    assert!(verify(
        &re,
        root,
        &word(&vec![97; 5000]),
        &Witness {
            entries: vec![Entry::Leaf]
        },
        &mut Meter { left: 1000 },
        &live()
    )
    .is_err());
    let all = re.all().unwrap();
    let mut cuts = Vec::with_capacity(100_000);
    cuts.extend([0, 1]);
    assert!(verify(
        &re,
        all,
        &word(&[97]),
        &Witness {
            entries: vec![Entry::Repeat(cuts)]
        },
        &mut Meter { left: 1000 },
        &live()
    )
    .is_err());
}

#[test]
fn wide_expansions_decline_before_spending_the_task_storage() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97; 64])).unwrap();
    let root = re.inter(vec![a; 100_000]).unwrap();
    let input = word(&[97; 64]);
    let mut meter = Meter { left: 5_000_000 };
    let (properties, nodes) = facts(&re, root, input.len(), &mut meter, &live()).unwrap();
    assert!(build(
        &re,
        root,
        &input,
        &properties,
        BuildOptions::new(entry_limit(input.len(), nodes).unwrap()),
        &mut meter,
        &live()
    )
    .unwrap()
    .is_none());
}

#[test]
fn repeated_union_scans_spend_their_own_work() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97; 64])).unwrap();
    let union = re.union(vec![a; 100_000]).unwrap();
    let root = re.pow(union, 1000.into()).unwrap();
    let input = word(&vec![97; 64_000]);
    let mut meter = Meter { left: 8_000_000 };
    let (properties, nodes) = facts(&re, root, input.len(), &mut meter, &live()).unwrap();
    assert!(build(
        &re,
        root,
        &input,
        &properties,
        BuildOptions::new(entry_limit(input.len(), nodes).unwrap()),
        &mut meter,
        &live()
    )
    .is_err());
}

#[test]
fn longer_structural_words_agree_with_the_exact_kernel() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let b = re.to_re(word(&[98])).unwrap();
    let empty = re.to_re(word(&[])).unwrap();
    let either = re.union(vec![a, b]).unwrap();
    let range = re.range(word(&[97]), word(&[98])).unwrap();
    let star = re.star(a).unwrap();
    let plus = re.plus(either).unwrap();
    let power = re.pow(a, 64.into()).unwrap();
    let looped = re.loop_(range, 64.into(), 96.into()).unwrap();
    let nullable = re.union(vec![empty, a]).unwrap();
    let padded = re.loop_(nullable, 96.into(), 96.into()).unwrap();
    let suffix = re.concat(vec![power, b]).unwrap();
    let intersection = re.inter(vec![looped, plus]).unwrap();
    let union = re.union(vec![power, looped]).unwrap();
    let roots = [
        star,
        plus,
        power,
        looped,
        padded,
        suffix,
        intersection,
        union,
    ];
    let mut agreements = 0;
    let mut verified = 0;
    let mut covered = [false; 4];
    for length in [64, 65, 80, 96] {
        for pattern in 0..5 {
            let points: Vec<u32> = (0..length)
                .map(|i| match pattern {
                    0 => 97,
                    1 => 98,
                    2 => 97 + (i % 2) as u32,
                    3 => {
                        if i + 1 == length {
                            98
                        } else {
                            97
                        }
                    }
                    _ => {
                        if i + 1 == length {
                            99
                        } else {
                            97
                        }
                    }
                })
                .collect();
            let input = word(&points);
            for root in roots {
                let want = re
                    .membership(root, &input, &RegexBudget::unbounded(), &live())
                    .unwrap();
                let (evidence, kinds) = re
                    .structural_witness_result(root, &input, 0, &live())
                    .unwrap();
                assert!(
                    !evidence || want,
                    "root {root}, length {length}, pattern {pattern}"
                );
                if evidence {
                    verified += 1;
                    for (seen, kind) in covered.iter_mut().zip(kinds) {
                        *seen |= kind;
                    }
                }
                let got = re
                    .membership_with_evidence(root, &input, RegexBudget::unbounded(), &live())
                    .unwrap()
                    .member;
                assert_eq!(got, want, "root {root}, length {length}, pattern {pattern}");
                agreements += 1;
            }
        }
    }
    assert_eq!(agreements, 160);
    assert!(verified >= 16, "verified only {verified}");
    assert_eq!(covered, [true; 4]);
}

#[test]
fn exact_membership_skips_unreachable_payloads_and_whole_word_copy() {
    let mut re = Re::new();
    let root = re.all().unwrap();
    let a = re.to_re(word(&[97])).unwrap();
    let large = ExactInteger::parse(&"9".repeat(10_000)).unwrap();
    re.loop_(a, 0.into(), large).unwrap();
    let input = word(&[97; 64]);
    let bound = re.membership_work(root, input.len(), &live()).unwrap() + 65;
    let run = re
        .membership_with_evidence(root, &input, RegexBudget::new(bound), &live())
        .unwrap();
    assert!(run.member);
    assert_eq!(run.work, bound);
    let mut subword_meter = Meter { left: usize::MAX };
    assert!(exact(&re, root, &input, 0..63, &mut subword_meter, &live()).unwrap());
    assert_eq!(
        usize::MAX - subword_meter.left,
        re.membership_work(root, 63, &live()).unwrap() + 65 + 63 * size_of::<u32>()
    );
}

#[test]
fn fitting_exact_evaluation_precedes_a_failing_structural_candidate() {
    let mut re = Re::new();
    let a = re.to_re(word(&[97])).unwrap();
    let b = re.to_re(word(&[98])).unwrap();
    let either = re.union(vec![a, b]).unwrap();
    let root = re.pow(either, 64.into()).unwrap();
    let input = word(&[98; 64]);
    assert!(
        !re.structural_witness_result(root, &input, 0, &live())
            .unwrap()
            .0
    );
    let mut meter = Meter { left: usize::MAX };
    assert!(exact(&re, root, &input, 0..input.len(), &mut meter, &live()).unwrap());
    let bound = usize::MAX - meter.left;
    assert!(
        re.membership_with_evidence(root, &input, RegexBudget::new(bound), &live())
            .unwrap()
            .member
    );
}

#[test]
fn exact_discovery_prepays_wide_edges_before_expanding_them() {
    let mut re = Re::new();
    let leaf = re.to_re(word(&[])).unwrap();
    let root = re.union(vec![leaf; 100_000]).unwrap();
    assert!(matches!(
        re.membership_with_evidence(root, &word(&[]), RegexBudget::new(100_100), &live()),
        Err(RegexError::Incomplete { .. })
    ));
    assert!(matches!(
        re.membership_with_evidence(u32::MAX, &word(&[]), RegexBudget::unbounded(), &live()),
        Err(RegexError::Invalid(_))
    ));
    let mut malformed = Re::new();
    let root = malformed.pow(1, 1.into()).unwrap();
    let error = malformed
        .membership_with_evidence(root, &word(&[]), RegexBudget::unbounded(), &live())
        .unwrap_err();
    assert!(matches!(error, RegexError::Invalid(_)));
}
