use super::*;
use crate::query::{CancellationToken, CheckLimits};

const TEST_WORK: usize = 100_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Variable,
    Or,
    Not,
    Ite,
    Word,
}

#[derive(Clone, Debug)]
struct Node {
    id: u32,
    kind: NodeKind<Kind>,
    sort: u32,
    width: Option<u32>,
    arguments: Vec<u32>,
    constant: Option<Vec<bool>>,
}

#[derive(Clone, Debug)]
struct Problem {
    epoch: u64,
    bool_sort: u32,
    nodes: Vec<Node>,
    widths: Vec<(u32, u32)>,
    roots: Vec<Root<u32>>,
    atoms: Vec<(u32, u32)>,
}

type TableMutation = (Table, fn(&mut Problem));

impl ProblemView for &Problem {
    type Id = u32;
    type Kind = Kind;
    type Sort = u32;
    type Atom = (u32, u32);

    fn epoch(&self) -> u64 {
        self.epoch
    }
    fn bool_sort(&self) -> u32 {
        self.bool_sort
    }
    fn node_count(&self) -> usize {
        self.nodes.len()
    }
    fn node(&self, index: usize) -> Option<NodeView<'_, u32, Kind, u32>> {
        self.nodes.get(index).map(|node| NodeView {
            id: node.id,
            kind: node.kind,
            sort: node.sort,
            width: node.width,
            arguments: &node.arguments,
            constant: node.constant.as_deref(),
        })
    }
    fn width_count(&self) -> usize {
        self.widths.len()
    }
    fn width(&self, index: usize) -> Option<(u32, u32)> {
        self.widths.get(index).copied()
    }
    fn root_count(&self) -> usize {
        self.roots.len()
    }
    fn root(&self, index: usize) -> Option<Root<u32>> {
        self.roots.get(index).copied()
    }
    fn atom_count(&self) -> usize {
        self.atoms.len()
    }
    fn atom(&self, index: usize) -> Option<(u32, u32)> {
        self.atoms.get(index).copied()
    }
}

fn root(ordinal: u32, node: u32) -> Root<u32> {
    Root { ordinal, node }
}

fn base() -> Problem {
    let kinds = [
        (NodeKind::Other(Kind::Variable), vec![]),
        (NodeKind::Other(Kind::Variable), vec![]),
        (NodeKind::BoolConst(true), vec![]),
        (NodeKind::BoolConst(false), vec![]),
        (NodeKind::And, vec![0, 1]),
        (NodeKind::And, vec![4, 0]),
        (NodeKind::Other(Kind::Or), vec![4, 3]),
        (NodeKind::Other(Kind::Not), vec![4]),
        (NodeKind::Other(Kind::Ite), vec![0, 4, 3]),
        (NodeKind::Other(Kind::Word), vec![]),
    ];
    let mut nodes: Vec<_> = kinds
        .into_iter()
        .enumerate()
        .map(|(index, (kind, arguments))| Node {
            id: u32::try_from(index).unwrap(),
            kind,
            sort: 0,
            width: None,
            arguments,
            constant: None,
        })
        .collect();
    nodes[9].sort = 1;
    nodes[9].width = Some(1);
    nodes[9].constant = Some(vec![false]);
    Problem {
        epoch: 71,
        bool_sort: 0,
        nodes,
        widths: vec![(1, 1)],
        roots: vec![root(19, 5)],
        atoms: vec![(0, 0), (1, 1)],
    }
}

fn shared_paths(paths: &[&[u32]]) -> Vec<crate::certify::conjunct::Path> {
    let mut builder = crate::certify::conjunct::PathBuilder::default();
    let mut prefixes = std::collections::HashMap::new();
    let mut tails = Vec::new();
    for path in paths {
        let mut parent = None;
        for &child in *path {
            parent = Some(
                *prefixes
                    .entry((parent, child))
                    .or_insert_with(|| builder.push(parent, child)),
            );
        }
        tails.push(parent);
    }
    let arena = builder.finish();
    tails.into_iter().map(|tail| arena.path(tail)).collect()
}

fn shared_path(path: &[u32]) -> crate::certify::conjunct::Path {
    shared_paths(&[path]).pop().unwrap()
}

fn share_record_paths(records: &mut [Step<u32>]) {
    let paths: Vec<_> = records.iter().map(|record| record.path.to_vec()).collect();
    let paths: Vec<_> = paths.iter().map(Vec::as_slice).collect();
    for (record, path) in records.iter_mut().zip(shared_paths(&paths)) {
        record.path = path;
    }
}

fn step(original: Root<u32>, path: &[u32], leaf: u32, action: Action) -> Step<u32> {
    Step {
        original,
        path: shared_path(path),
        leaf,
        rule: if path.is_empty() {
            Rule::OriginalRoot
        } else {
            Rule::ConjunctElimination
        },
        action,
    }
}

fn nested() -> (Problem, Problem, Vec<Step<u32>>) {
    let original = base();
    let mut target = original.clone();
    target.roots = vec![root(0, 0), root(1, 1), root(2, 0)];
    let mut records = vec![
        step(original.roots[0], &[0, 0], 0, Action::Keep),
        step(original.roots[0], &[0, 1], 1, Action::Keep),
        step(original.roots[0], &[1], 0, Action::Keep),
    ];
    share_record_paths(&mut records);
    (original, target, records)
}

fn outcome(original: &Problem, target: &Problem, records: &[Step<u32>]) -> Result<(), Error> {
    let control = CheckControl::new(&CheckLimits::default());
    check(original, target, records, &control, TEST_WORK).map(|_| ())
}

#[test]
fn trailing_record_after_valid_root_normalization_is_rejected() {
    let (original, target, mut records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records.push(records[0].clone());
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
    records.pop();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
}

#[test]
fn extra_root_record_is_rejected() {
    let mut original = base();
    original.roots = vec![root(7, 0)];
    let mut target = original.clone();
    target.roots = vec![root(0, 0)];
    let mut records = vec![step(original.roots[0], &[], 0, Action::Keep)];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records.push(step(root(99, 1), &[], 1, Action::Keep));
    assert_eq!(records.len(), 2);
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn nested_conjunction_paths_select_exact_leaves() {
    let (original, target, mut records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].leaf = 1;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn direct_root_rule_requires_the_original_node_and_empty_path() {
    let mut original = base();
    original.roots = vec![root(38, 0)];
    let mut target = original.clone();
    target.roots = vec![root(0, 0)];
    let mut records = vec![step(original.roots[0], &[], 0, Action::Keep)];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].rule = Rule::ConjunctElimination;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn shared_and_duplicate_occurrences_are_not_deduplicated() {
    let (mut original, mut target, mut records) = nested();
    original.roots.push(root(81, 5));
    records.extend([
        step(original.roots[1], &[0, 0], 0, Action::Keep),
        step(original.roots[1], &[0, 1], 1, Action::Keep),
        step(original.roots[1], &[1], 0, Action::Keep),
    ]);
    target.roots.extend([root(3, 0), root(4, 1), root(5, 0)]);
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records.remove(3);
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn a_valid_shared_leaf_path_cannot_replace_another_occurrence() {
    let mut original = base();
    original.nodes[5].arguments = vec![4, 4];
    let mut target = original.clone();
    target.roots = vec![root(0, 0), root(1, 1), root(2, 0), root(3, 1)];
    let mut records = vec![
        step(original.roots[0], &[0, 0], 0, Action::Keep),
        step(original.roots[0], &[0, 1], 1, Action::Keep),
        step(original.roots[0], &[1, 0], 0, Action::Keep),
        step(original.roots[0], &[1, 1], 1, Action::Keep),
    ];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].path = shared_path(&[1, 0]);
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn authenticated_true_is_removed_and_false_remains_asserted() {
    let mut original = base();
    original.roots = vec![root(4, 2), root(39, 3)];
    let mut target = original.clone();
    target.roots = vec![root(0, 3)];
    let mut records = vec![
        step(original.roots[0], &[], 2, Action::DropTrue),
        step(original.roots[1], &[], 3, Action::Keep),
    ];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].action = Action::Keep;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
    records[0].action = Action::DropTrue;
    records[1].action = Action::DropTrue;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn empty_and_true_only_roots_cannot_assert_an_unreachable_false() {
    let mut original = base();
    original.roots.clear();
    let mut target = original.clone();
    assert_eq!(outcome(&original, &target, &[]), Ok(()));
    target.roots = vec![root(0, 3)];
    assert_eq!(outcome(&original, &target, &[]), Err(Error::InvalidTarget));
    original.roots = vec![root(32, 2)];
    target = original.clone();
    target.roots.clear();
    let mut records = vec![step(original.roots[0], &[], 2, Action::DropTrue)];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].leaf = 3;
    records[0].action = Action::Keep;
    target.roots = vec![root(0, 3)];
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

fn boundary(node: u32) {
    let mut original = base();
    original.roots = vec![root(92, node)];
    let mut target = original.clone();
    target.roots = vec![root(0, node)];
    let mut records = vec![step(original.roots[0], &[], node, Action::Keep)];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0] = step(original.roots[0], &[0, 0], 0, Action::Keep);
    target.roots = vec![root(0, 0)];
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn or_is_an_opaque_asserted_root() {
    boundary(6);
}

#[test]
fn not_is_an_opaque_asserted_root() {
    boundary(7);
}

#[test]
fn ite_is_an_opaque_asserted_root() {
    boundary(8);
}

#[test]
fn wrong_index_and_rule_identity_are_rejected() {
    let (original, target, mut records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let original_path = records[0].path.to_vec();
    let mut wrong_path = original_path.clone();
    wrong_path[0] = u32::MAX;
    records[0].path = shared_path(&wrong_path);
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
    records[0].path = shared_path(&original_path);
    records[0].rule = Rule::OriginalRoot;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn missing_and_foreign_original_premises_are_rejected() {
    let (original, target, mut records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[0].original.ordinal += 1;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
    records[0].original = original.roots[0];
    records[0].original.node = 4;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
    assert_eq!(
        outcome(&original, &target, &records[..2]),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn boolean_false_cannot_be_a_one_bit_word_zero() {
    let mut original = base();
    original.roots = vec![root(0, 3)];
    let target = original.clone();
    let records = vec![step(original.roots[0], &[], 3, Action::Keep)];
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    original.nodes[3].width = Some(1);
    original.nodes[3].sort = 1;
    let target = original.clone();
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidBoolean)
    );
    let mut original = base();
    original.roots = vec![root(0, 9)];
    let target = original.clone();
    let records = vec![step(original.roots[0], &[], 9, Action::Keep)];
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidBoolean)
    );
}

#[test]
fn boolean_nodes_and_roots_require_the_declared_boolean_sort() {
    let (original, target, records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let mut changed = original.clone();
    changed.nodes[2].sort = 1;
    let mut changed_target = changed.clone();
    changed_target.roots = target.roots.clone();
    assert_eq!(
        outcome(&changed, &changed_target, &records),
        Err(Error::InvalidBoolean)
    );
    let mut changed = original.clone();
    changed.nodes = [0, 1, 4, 6]
        .into_iter()
        .map(|index| original.nodes[index].clone())
        .collect();
    changed.nodes[0].sort = 1;
    changed.nodes[1].sort = 1;
    changed.nodes[2].sort = 1;
    changed.nodes[3].arguments = vec![4, 0];
    changed.roots = vec![root(0, 6)];
    let record = step(changed.roots[0], &[], 6, Action::Keep);
    assert_eq!(
        outcome(&changed, &changed, &[record]),
        Err(Error::InvalidBoolean)
    );
    let mut changed = original.clone();
    changed.nodes = vec![original.nodes[0].clone(), original.nodes[9].clone()];
    changed.nodes[0].sort = 1;
    changed.roots = vec![root(0, 0)];
    let record = step(changed.roots[0], &[], 0, Action::Keep);
    assert_eq!(
        outcome(&changed, &changed, &[record]),
        Err(Error::InvalidBoolean)
    );
    let mut changed = target.clone();
    changed.bool_sort = 1;
    assert_eq!(
        outcome(&original, &changed, &records),
        Err(Error::Changed(Table::Nodes))
    );
}

#[test]
fn kept_roots_must_have_dense_ordinals_and_complete_order() {
    let (original, mut target, records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    target.roots[0].ordinal = 7;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidTarget)
    );
    target.roots[0].ordinal = 0;
    target.roots[0].node = 1;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidTarget)
    );
    target.roots[0].node = 0;
    target.roots.push(root(3, 0));
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn every_unchanged_table_and_node_field_is_checked() {
    let (original, target, records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let node_mutations: Vec<fn(&mut Node)> = vec![
        |node| node.id += 1,
        |node| node.kind = NodeKind::Other(Kind::Not),
        |node| node.sort += 1,
        |node| node.width = Some(2),
        |node| node.arguments.push(0),
        |node| node.constant = None,
        |node| node.constant.as_mut().unwrap()[0] = true,
    ];
    for mutate in node_mutations {
        let mut changed = target.clone();
        mutate(&mut changed.nodes[9]);
        assert_eq!(
            outcome(&original, &changed, &records),
            Err(Error::Changed(Table::Nodes))
        );
    }
    let mutations: Vec<TableMutation> = vec![
        (Table::Epoch, |p| p.epoch += 1),
        (Table::Nodes, |p| {
            p.nodes.pop();
        }),
        (Table::Widths, |p| p.widths[0].1 += 1),
        (Table::Widths, |p| p.widths.push((2, 2))),
        (Table::Atoms, |p| p.atoms[0].1 += 1),
        (Table::Atoms, |p| {
            p.atoms.pop();
        }),
    ];
    for (table, mutate) in mutations {
        let mut changed = target.clone();
        mutate(&mut changed);
        assert_eq!(
            outcome(&original, &changed, &records),
            Err(Error::Changed(table))
        );
    }
    let mut changed = target.clone();
    changed.nodes[4].arguments[1] = 0;
    assert_eq!(
        outcome(&original, &changed, &records),
        Err(Error::Changed(Table::Nodes))
    );
}

#[test]
fn same_epoch_different_original_does_not_reuse_acceptance() {
    let (original, target, records) = nested();
    let control = CheckControl::new(&CheckLimits::default());
    let accepted = check(&original, &target, &records, &control, TEST_WORK).unwrap();
    let mut other = original.clone();
    other.roots[0].node = 4;
    assert!(matches!(
        accepted.bind(&other, &target, &control, TEST_WORK),
        Err(Error::Changed(Table::Roots))
    ));
    other.roots = original.roots.clone();
    other.nodes[0].kind = NodeKind::Other(Kind::Not);
    assert!(matches!(
        accepted.bind(&other, &target, &control, TEST_WORK),
        Err(Error::Changed(Table::Nodes))
    ));
}

#[test]
fn actual_compile_input_must_equal_the_accepted_target() {
    let (original, target, records) = nested();
    let control = CheckControl::new(&CheckLimits::default());
    let accepted = check(&original, &target, &records, &control, TEST_WORK).unwrap();
    let cloned_target = target.clone();
    assert!(std::ptr::eq(
        accepted
            .bind(&original, &cloned_target, &control, TEST_WORK)
            .unwrap(),
        &cloned_target
    ));
    assert!(matches!(
        accepted.bind(&original, &original, &control, TEST_WORK),
        Err(Error::Changed(Table::Roots))
    ));
    let mut changed = target.clone();
    changed.nodes[9].constant.as_mut().unwrap()[0] = true;
    assert!(matches!(
        accepted.bind(&original, &changed, &control, TEST_WORK),
        Err(Error::Changed(Table::Nodes))
    ));
}

#[test]
fn invalid_graphs_do_not_create_an_accepted_result() {
    let (original, target, records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let mut changed = original.clone();
    changed.nodes[0].id = 1;
    assert_eq!(
        outcome(&changed, &changed, &records),
        Err(Error::InvalidOriginal)
    );
    let mut changed = original.clone();
    changed.nodes[4].arguments[0] = 5;
    assert_eq!(
        outcome(&changed, &changed, &records),
        Err(Error::InvalidOriginal)
    );
    let mut changed = original.clone();
    changed.nodes[4].arguments.truncate(1);
    assert_eq!(
        outcome(&changed, &changed, &records),
        Err(Error::InvalidBoolean)
    );
}

#[test]
fn work_exhaustion_and_cancellation_return_no_token() {
    let (original, target, records) = nested();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        check(&original, &target, &records, &control, 0),
        Err(Error::WorkLimit { limit: 0 })
    ));
    let minimum = (1..TEST_WORK)
        .find(|limit| check(&original, &target, &records, &control, *limit).is_ok())
        .unwrap();
    assert!(matches!(
        check(&original, &target, &records, &control, minimum - 1),
        Err(Error::WorkLimit { .. })
    ));
    let accepted = check(&original, &target, &records, &control, minimum).unwrap();
    assert!(matches!(
        accepted.bind(&original, &target, &control, 0),
        Err(Error::WorkLimit { limit: 0 })
    ));
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        check(&original, &target, &records, &stopped, TEST_WORK),
        Err(Error::Stopped(StopReason::Cancelled))
    ));
    assert!(matches!(
        accepted.bind(&original, &target, &stopped, TEST_WORK),
        Err(Error::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn deep_shared_frontier_stops_without_accepting_a_prefix() {
    use std::cell::Cell;
    use std::time::Duration;

    let mut original = base();
    let mut child = 0;
    for _ in 0..4096 {
        let id = u32::try_from(original.nodes.len()).unwrap();
        original.nodes.push(Node {
            id,
            kind: NodeKind::And,
            sort: original.bool_sort,
            width: None,
            arguments: vec![child, child],
            constant: None,
        });
        child = id;
    }
    original.roots = vec![root(17, child)];
    let target = original.clone();
    assert!(matches!(
        check(
            &original,
            &target,
            &[],
            &CheckControl::new(&CheckLimits::default()),
            30_000
        ),
        Err(Error::WorkLimit { limit: 30_000 })
    ));
    let polls = Cell::new(0);
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let count = polls.get();
            polls.set(count + 1);
            if count >= 30_000 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert!(matches!(
        check(&original, &target, &[], &stopped, TEST_WORK),
        Err(Error::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn a_later_record_cannot_reuse_another_cached_path() {
    let (mut original, mut target, _) = nested();
    original.nodes[4].arguments = vec![0, 0];
    target.nodes = original.nodes.clone();
    target.roots = vec![root(0, 0), root(1, 0), root(2, 0)];
    let mut records = vec![
        step(original.roots[0], &[0, 0], 0, Action::Keep),
        step(original.roots[0], &[0, 1], 0, Action::Keep),
        step(original.roots[0], &[1], 0, Action::Keep),
    ];
    share_record_paths(&mut records);
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[1].path = records[0].path.clone();
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn repeated_root_nodes_retain_each_occurrence_ordinal() {
    let (mut original, mut target, mut records) = nested();
    original.roots.push(root(81, 5));
    records.extend([
        step(original.roots[1], &[0, 0], 0, Action::Keep),
        step(original.roots[1], &[0, 1], 1, Action::Keep),
        step(original.roots[1], &[1], 0, Action::Keep),
    ]);
    target.roots.extend([root(3, 0), root(4, 1), root(5, 0)]);
    share_record_paths(&mut records);
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[3].original.ordinal = original.roots[0].ordinal;
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn separate_path_arenas_can_supply_one_record_list() {
    let mut original = base();
    original.nodes[4].arguments = vec![0, 0];
    original.roots = vec![root(19, 4)];
    let mut target = original.clone();
    target.roots = vec![root(0, 0), root(1, 0)];
    let other = shared_paths(&[&[1], &[0]]);
    let mut records = vec![
        step(original.roots[0], &[0], 0, Action::Keep),
        step(original.roots[0], &[1], 0, Action::Keep),
    ];
    records[1].path = other[0].clone();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[1].path = other[1].clone();
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn cached_prefix_indices_are_local_to_their_arena() {
    let mut original = base();
    original.nodes[5].arguments = vec![4, 4];
    original.roots.push(root(81, 5));
    let mut target = original.clone();
    target.roots = (0..8).map(|index| root(index, index % 2)).collect();
    let mut records = Vec::new();
    for &original in &original.roots {
        for (path, leaf) in [
            (&[0, 0][..], 0),
            (&[0, 1][..], 1),
            (&[1, 0][..], 0),
            (&[1, 1][..], 1),
        ] {
            records.push(step(original, path, leaf, Action::Keep));
        }
    }
    share_record_paths(&mut records);
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let other = shared_paths(&[&[1, 0], &[0, 0]]);
    records[4].path = other[0].clone();
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn shared_arena_prefixes_are_resolved_again_for_each_root_node() {
    let mut original = base();
    original.nodes.push(Node {
        id: 10,
        kind: NodeKind::And,
        sort: 0,
        width: None,
        arguments: vec![0, 4],
        constant: None,
    });
    original.roots.push(root(81, 10));
    let mut target = original.clone();
    target.roots = [0, 1, 0, 0, 0, 1]
        .into_iter()
        .enumerate()
        .map(|(ordinal, node)| root(u32::try_from(ordinal).unwrap(), node))
        .collect();
    let mut records = vec![
        step(original.roots[0], &[0, 0], 0, Action::Keep),
        step(original.roots[0], &[0, 1], 1, Action::Keep),
        step(original.roots[0], &[1], 0, Action::Keep),
        step(original.roots[1], &[0], 0, Action::Keep),
        step(original.roots[1], &[1, 0], 0, Action::Keep),
        step(original.roots[1], &[1, 1], 1, Action::Keep),
    ];
    share_record_paths(&mut records);
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    records[4].path = records[0].path.clone();
    assert_eq!(
        outcome(&original, &target, &records),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn malformed_later_records_are_rejected_after_shared_prefixes_are_warm() {
    let (original, target, records) = nested();
    assert_eq!(outcome(&original, &target, &records), Ok(()));
    let mut outcomes = Vec::new();
    for mutation in 0..9 {
        let mut changed = records.clone();
        let mut changed_target = target.clone();
        match mutation {
            0 => changed[2].original.ordinal += 1,
            1 => changed[2].leaf = 1,
            2 => changed[2].rule = Rule::OriginalRoot,
            3 => {
                changed[2].action = Action::DropTrue;
                changed_target.roots.pop();
            }
            _ => {
                let mut builder = crate::certify::conjunct::PathBuilder::default();
                let tail = match mutation {
                    4 => None,
                    5 => Some(builder.push(None, u32::MAX)),
                    6 => Some(builder.push(None, 0)),
                    7 => {
                        let parent = builder.push(None, 0);
                        Some(builder.push(Some(parent), 0))
                    }
                    8 => Some(usize::MAX),
                    _ => unreachable!(),
                };
                changed[2].path = builder.finish().path(tail);
            }
        }
        outcomes.push(outcome(&original, &changed_target, &changed));
    }
    assert_eq!(outcomes, vec![Err(Error::InvalidRecord); 9]);
}
