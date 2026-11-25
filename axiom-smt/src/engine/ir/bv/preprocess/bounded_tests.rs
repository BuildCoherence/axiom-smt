use super::*;
use crate::query::CheckLimits;

const LIMIT: usize = 100_000;

struct Example {
    source: BvProblem,
    x: IrId,
    y: IrId,
    one: IrId,
    sum: IrId,
}

fn example() -> Example {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    let [x, y] = ["x", "y"].map(|name| {
        let declaration = context.declare(name, &[], word).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap()
    });
    let one = arena
        .intern_bv_constant(word, &[true, false, false, false])
        .unwrap();
    let first = arena.intern_bv_equal(x, y).unwrap();
    let second = arena.intern_bv_equal(y, one).unwrap();
    let sum = arena.intern_bv_add(x, y).unwrap();
    let product = arena.intern_bv_multiply(sum, sum).unwrap();
    let last = arena.intern_bv_equal(product, one).unwrap();
    Example {
        source: arena.freeze_bv_problem(&[first, second, last]).unwrap(),
        x,
        y,
        one,
        sum,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn run(
    source: &BvProblem,
    redirect: &[(IrId, IrId)],
    dropped: &[u32],
    limit: usize,
) -> Result<(BvProblem, Vec<usize>), Error> {
    source.bounded_substitute(
        &redirect.iter().copied().collect(),
        &dropped.iter().copied().collect(),
        &mut Work::new(&control(), limit),
    )
}

#[test]
fn bounded_rebuild_matches_legacy_for_chains_and_shared_children() {
    let Example {
        source, x, y, one, ..
    } = example();
    for redirects in [vec![(x, y)], vec![(x, y), (y, one)]] {
        let dropped = if redirects.len() == 1 {
            vec![0]
        } else {
            vec![0, 1]
        };
        let bounded = run(&source, &redirects, &dropped, LIMIT).unwrap();
        let legacy = source
            .substitute(
                &redirects.into_iter().collect(),
                &dropped.into_iter().collect(),
                &control(),
            )
            .unwrap();
        assert_eq!(bounded, legacy);
        assert_eq!(bounded.1.len(), source.nodes.len());
        assert!(bounded.0.nodes.len() < source.nodes.len());
        assert_eq!(bounded.0.roots[0].ordinal, 0);
    }
}

#[test]
fn bounded_rebuild_rejects_variable_and_operator_cycles() {
    let Example {
        source, x, y, sum, ..
    } = example();
    for redirects in [vec![(x, x)], vec![(x, y), (y, x)], vec![(x, sum)]] {
        assert_eq!(run(&source, &redirects, &[0], LIMIT), Err(Error::Invalid));
    }
}

#[test]
fn bounded_rebuild_rejects_missing_and_duplicate_identities() {
    let Example {
        mut source, x, y, ..
    } = example();
    let missing = IrId {
        epoch: source.epoch,
        index: u32::MAX,
    };
    assert_eq!(
        run(&source, &[(x, missing)], &[0], LIMIT),
        Err(Error::Invalid)
    );
    assert_eq!(
        run(&source, &[(missing, y)], &[0], LIMIT),
        Err(Error::Invalid)
    );
    assert_eq!(
        run(&source, &[(x, y)], &[u32::MAX], LIMIT),
        Err(Error::Invalid)
    );
    source.nodes[1].id = source.nodes[0].id;
    assert_eq!(run(&source, &[(x, y)], &[0], LIMIT), Err(Error::Invalid));
}

#[test]
fn bounded_rebuild_rejects_bad_arguments_and_constant_identity_payloads() {
    let Example {
        source,
        x,
        y,
        one,
        sum,
    } = example();
    let mut bad = source.clone();
    let sum = bad.nodes.iter().position(|node| node.id == sum).unwrap();
    bad.nodes[sum].arguments[0] = IrId {
        epoch: source.epoch,
        index: u32::MAX,
    };
    assert_eq!(run(&bad, &[(x, y)], &[0], LIMIT), Err(Error::Invalid));

    let mut nodes = source.nodes.to_vec();
    let mut constant = nodes.iter().find(|node| node.id == one).unwrap().clone();
    constant.id = target_id(source.epoch, nodes.len()).unwrap();
    constant.constant = Some(Arc::from([false, false, false, false]));
    nodes.push(constant);
    bad = source.clone();
    bad.nodes = nodes.into_boxed_slice();
    assert_eq!(run(&bad, &[(x, y)], &[0], LIMIT), Err(Error::Invalid));
}

#[test]
fn bounded_rebuild_keeps_all_nodes_when_every_root_is_dropped() {
    let Example {
        source, x, y, one, ..
    } = example();
    let (target, image) = run(&source, &[(x, y), (y, one)], &[0, 1, 2], LIMIT).unwrap();
    assert!(target.roots.is_empty());
    assert!(!target.nodes.is_empty());
    assert_eq!(image.len(), source.nodes.len());
    assert!(image.iter().all(|index| *index < target.nodes.len()));
    assert!(!target.atoms.is_empty());
}

#[test]
fn bounded_rebuild_limit_is_local_and_checked_through_the_final_copy() {
    let Example { source, x, y, .. } = example();
    let required = (0..LIMIT)
        .find(|limit| run(&source, &[(x, y)], &[0], *limit).is_ok())
        .unwrap();
    assert!(required > source.nodes.len());
    let control = control();
    assert_eq!(
        source.bounded_substitute(
            &[(x, y)].into_iter().collect(),
            &[0].into_iter().collect(),
            &mut Work::new(&control, required - 1),
        ),
        Err(Error::Limit)
    );
    assert!(!control.work_stopped());
    assert!(run(&source, &[(x, y)], &[0], required).is_ok());
}

#[test]
fn bounded_rebuild_merges_identical_ordered_children_after_substitution() {
    let Example {
        mut source,
        x,
        y,
        one,
        ..
    } = example();
    let mut nodes = source.nodes.to_vec();
    let mut first = nodes
        .iter()
        .find(|node| node.arguments.as_ref() == [x, y])
        .unwrap()
        .clone();
    first.id = target_id(source.epoch, nodes.len()).unwrap();
    first.kind = IrKind::BitVector(BvKind::Add);
    first.sort = nodes.iter().find(|node| node.id == one).unwrap().sort;
    first.width = nodes.iter().find(|node| node.id == one).unwrap().width;
    first.arguments = Box::new([x, one]);
    let a = first.id;
    nodes.push(first.clone());
    first.id = target_id(source.epoch, nodes.len()).unwrap();
    first.arguments = Box::new([y, one]);
    let b = first.id;
    nodes.push(first);
    source.nodes = nodes.into_boxed_slice();
    let (target, image) = run(&source, &[(x, y)], &[0], LIMIT).unwrap();
    let a = source.nodes.iter().position(|node| node.id == a).unwrap();
    let b = source.nodes.iter().position(|node| node.id == b).unwrap();
    assert_eq!(image[a], image[b]);
    assert!(target.nodes.len() < source.nodes.len());
}

#[test]
fn exact_box_refuses_shrink_and_transfers_full_capacity_without_moving() {
    let mut spare = Vec::with_capacity(8);
    spare.push(7u8);
    assert_eq!(box_exact(spare), Err(Error::Allocation));

    let full = vec![3u8, 5, 8];
    assert_eq!(full.capacity(), full.len());
    let pointer = full.as_ptr();
    let boxed = box_exact(full).unwrap();
    assert_eq!(boxed.as_ptr(), pointer);
    assert_eq!(&*boxed, &[3, 5, 8]);
}

#[test]
fn fallible_box_moves_nonclone_values_and_preserves_drop_ownership() {
    struct Value(usize, std::rc::Rc<std::cell::Cell<usize>>);
    impl Drop for Value {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    let drops = std::rc::Rc::new(std::cell::Cell::new(0));
    let mut values = Vec::with_capacity(8);
    values.push(Value(13, drops.clone()));
    values.push(Value(21, drops.clone()));
    let old = values.as_ptr();
    let boxed = boxed_values(values, &mut Work::new(&control(), 2)).unwrap();
    assert_ne!(boxed.as_ptr(), old);
    assert_eq!(
        boxed.iter().map(|value| value.0).collect::<Vec<_>>(),
        [13, 21]
    );
    assert_eq!(drops.get(), 0);
    drop(boxed);
    assert_eq!(drops.get(), 2);
}

#[test]
fn fallible_box_charges_repacking_and_keeps_limit_local() {
    let mut values = Vec::with_capacity(8);
    values.extend_from_slice(&[2u8, 4, 6]);
    let control = control();
    assert_eq!(
        boxed_values(values, &mut Work::new(&control, 2)),
        Err(Error::Limit)
    );
    assert!(!control.work_stopped());

    let full = vec![2u8, 4, 6];
    let pointer = full.as_ptr();
    let boxed = boxed_values(full, &mut Work::new(&control, 0)).unwrap();
    assert_eq!(boxed.as_ptr(), pointer);
}

#[test]
fn fallible_box_preserves_empty_and_zero_sized_values() {
    let empty = Vec::<u8>::with_capacity(8);
    assert!(boxed_values(empty, &mut Work::new(&control(), 0))
        .unwrap()
        .is_empty());
    let zero_sized = vec![(); 3];
    assert_eq!(
        boxed_values(zero_sized, &mut Work::new(&control(), 0))
            .unwrap()
            .len(),
        3
    );
}
