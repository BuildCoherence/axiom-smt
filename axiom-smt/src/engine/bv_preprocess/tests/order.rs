use super::*;
use crate::engine::hash::FxHashSet;

#[test]
fn redirected_nodes_share_one_slot_and_atom() {
    let mut fx = Fx::new(&[("x", W), ("y", W), ("z", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let z = fx.var("z");
    let left = fx.add(x, z);
    let right = fx.add(y, z);
    let left_eq = fx.equal(left, z);
    let right_eq = fx.equal(right, z);
    let left_lt = fx.ult(left, z);
    let right_lt = fx.ult(right, z);
    let original = fx.finish(&[left_eq, right_eq, left_lt, right_lt]);
    let (transformed, image) = original
        .substitute(
            &FxHashMap::from_iter([(x, y)]),
            &FxHashSet::default(),
            &control(),
        )
        .unwrap();
    let position = |id| {
        original
            .nodes()
            .iter()
            .position(|node| node.id == id)
            .unwrap()
    };
    for (a, b) in [
        (x, y),
        (left, right),
        (left_eq, right_eq),
        (left_lt, right_lt),
    ] {
        assert_eq!(image[position(a)], image[position(b)]);
    }
    assert_eq!(transformed.nodes().len(), original.nodes().len() - 4);
    assert_eq!(transformed.roots()[0].node, transformed.roots()[1].node);
    assert_eq!(transformed.roots()[2].node, transformed.roots()[3].node);
    assert_eq!(transformed.atoms().len(), 2);
    assert_eq!(
        transformed
            .atoms()
            .iter()
            .map(|(_, kind)| *kind)
            .collect::<FxHashSet<_>>()
            .len(),
        transformed.atoms().len()
    );
}

#[test]
fn dropped_roots_leave_dense_ordinals_for_the_next_rewrite() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let first = fx.equal(x, one);
    let second = fx.equal(x, two);
    let original = fx.finish(&[first, second, first, second, first]);
    let (transformed, image) = original
        .substitute(
            &FxHashMap::default(),
            &FxHashSet::from_iter([0, 2]),
            &control(),
        )
        .unwrap();
    let expected: Vec<_> = [second, second, first]
        .into_iter()
        .map(|id| {
            let position = original
                .nodes()
                .iter()
                .position(|node| node.id == id)
                .unwrap();
            transformed.nodes()[image[position]].id
        })
        .collect();
    assert_eq!(
        transformed
            .roots()
            .iter()
            .map(|root| (root.ordinal, root.node))
            .collect::<Vec<_>>(),
        vec![(0, expected[0]), (1, expected[1]), (2, expected[2])]
    );
    let (again, _) = transformed
        .substitute(
            &FxHashMap::default(),
            &FxHashSet::from_iter([1]),
            &control(),
        )
        .unwrap();
    assert_eq!(
        again
            .roots()
            .iter()
            .map(|root| (root.ordinal, root.node))
            .collect::<Vec<_>>(),
        vec![(0, expected[0]), (1, expected[2])]
    );
}

#[test]
#[cfg(not(feature = "certify"))]
fn reconstruction_composes_maps_after_an_existing_boolean_constant() {
    let mut fx = Fx::new(&[("x", W), ("y", W), ("z", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let z = fx.var("z");
    let truth = fx.bconst(true);
    let one = fx.const_(1);
    let zero = fx.const_(0);
    let three = fx.const_(3);
    let def_x = fx.equal(x, one);
    let def_y = fx.equal(y, zero);
    let atom = fx.ult(y, x);
    let other = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[atom, truth])
        .unwrap();
    let sum = fx.add(z, one);
    let goal = fx.equal(sum, three);
    let original = fx.finish(&[truth, def_x, def_y, atom, other, goal]);
    let (transformed, record, candidate) = reconstructed(&original);
    assert!(record.steps.iter().any(|step| step.constant == Some(true)));
    let restored = reconstruct(&original, &transformed, &candidate, &record, &control()).unwrap();
    assert_eq!(
        restored
            .nodes
            .iter()
            .find(|node| node.source == z)
            .unwrap()
            .bits,
        bits_of(2)
    );
    assert!(matches!(
        guard(&original, &restored, &control()),
        GuardOutcome::Accepted
    ));
}

fn branches() -> BvProblem {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let left = fx.add(x, one);
    let two = fx.const_(2);
    let right = fx.add(y, two);
    let root = fx.equal(left, right);
    fx.finish(&[root])
}

#[test]
fn unchanged_problem_is_node_for_node_identical() {
    let original = branches();
    let (transformed, record) = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => (problem, record),
        PreprocessOutcome::Unsat => panic!("satisfiable branches"),
    };
    assert!(record.steps.is_empty());
    assert_eq!(transformed, original);
    assert_eq!(
        record.value_source,
        (0..original.nodes().len()).collect::<Vec<_>>()
    );
}

#[test]
fn empty_substitution_preserves_node_ids_atoms_and_order() {
    let original = branches();
    let (transformed, image) = original
        .substitute(&FxHashMap::default(), &FxHashSet::default(), &control())
        .unwrap();
    assert_eq!(transformed, original);
    assert_eq!(image, (0..original.nodes().len()).collect::<Vec<_>>());
}

#[test]
fn one_substitution_keeps_survivors_in_source_order() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let definition = fx.equal(x, one);
    let left = fx.add(y, one);
    let two = fx.const_(2);
    let right = fx.add(y, two);
    let goal = fx.equal(left, right);
    let original = fx.finish(&[definition, goal]);
    let (transformed, image) = original
        .substitute(
            &FxHashMap::from_iter([(x, one)]),
            &FxHashSet::from_iter([0]),
            &control(),
        )
        .unwrap();
    let survivors: Vec<_> = original
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| node.id != x)
        .collect();
    assert_eq!(transformed.nodes().len(), survivors.len());
    for (position, (source, node)) in survivors.iter().enumerate() {
        assert_eq!(image[*source], position);
        assert_eq!(transformed.nodes()[position].kind, node.kind);
        assert_eq!(transformed.nodes()[position].constant, node.constant);
        assert_eq!(
            transformed.nodes()[position].arguments,
            node.arguments
                .iter()
                .map(|argument| {
                    let source = original
                        .nodes()
                        .iter()
                        .position(|n| n.id == *argument)
                        .unwrap();
                    transformed.nodes()[image[source]].id
                })
                .collect::<Vec<_>>()
                .into_boxed_slice()
        );
    }
    assert_eq!(transformed.roots().len(), 1);
    assert_eq!(
        transformed.roots()[0].node,
        transformed.nodes()[image[original.nodes().len() - 1]].id
    );
}

#[test]
fn substitution_pulls_a_later_rhs_before_its_first_use() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let use_x = fx.add(x, one);
    let use_y = fx.add(y, one);
    let goal = fx.equal(use_x, use_y);
    let two = fx.const_(2);
    let definition = fx.equal(x, two);
    let original = fx.finish(&[goal, definition]);
    let (transformed, image) = original
        .substitute(
            &FxHashMap::from_iter([(x, two)]),
            &FxHashSet::from_iter([1]),
            &control(),
        )
        .unwrap();
    for (index, node) in transformed.nodes().iter().enumerate() {
        for argument in &node.arguments {
            assert!(transformed.nodes()[..index]
                .iter()
                .any(|n| n.id == *argument));
        }
    }
    let position = |id| {
        original
            .nodes()
            .iter()
            .position(|node| node.id == id)
            .unwrap()
    };
    assert_eq!(image[position(x)], image[position(two)]);
    assert!(image[position(two)] < image[position(use_x)]);
    assert!(image[position(use_x)] < image[position(use_y)]);
}

#[test]
fn substitution_rejects_a_redirect_cycle() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let goal = fx.equal(x, y);
    let original = fx.finish(&[goal]);
    assert!(original
        .substitute(
            &FxHashMap::from_iter([(x, y), (y, x)]),
            &FxHashSet::default(),
            &control()
        )
        .is_err());
}

#[test]
fn redirected_root_does_not_pull_its_rhs_ahead_of_survivors() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let y = fx.var("y");
    let one = fx.const_(1);
    let goal = fx.equal(y, one);
    let truth = fx.bconst(true);
    let original = fx.finish(&[atom, goal, truth]);
    let (transformed, image) = original
        .substitute(
            &FxHashMap::from_iter([(atom, truth)]),
            &FxHashSet::from_iter([0]),
            &control(),
        )
        .unwrap();
    for (expected, (source, _)) in original
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| node.id != atom)
        .enumerate()
    {
        assert_eq!(image[source], expected);
    }
    assert_eq!(transformed.nodes().len(), original.nodes().len() - 1);
}

#[test]
fn empty_redirect_still_drops_the_requested_root() {
    let original = branches();
    let (transformed, _) = original
        .substitute(
            &FxHashMap::default(),
            &FxHashSet::from_iter([0]),
            &control(),
        )
        .unwrap();
    assert!(transformed.roots().is_empty());
    assert_eq!(transformed.nodes().len(), original.nodes().len());
}

#[test]
fn boolean_constants_after_identity_substitution_keep_unique_ids() {
    let mut fx = Fx::new(&[("x", W), ("y", W), ("unused", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let truth = fx.bconst(true);
    let other = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[atom, truth])
        .unwrap();
    let original = fx.finish(&[atom, other]);
    let (identity, _) = original
        .substitute(&FxHashMap::default(), &FxHashSet::default(), &control())
        .unwrap();
    let augmented = identity.with_boolean_constants(&control()).unwrap();
    assert_eq!(
        augmented
            .nodes()
            .iter()
            .map(|node| node.id)
            .collect::<FxHashSet<_>>()
            .len(),
        augmented.nodes().len()
    );
    assert_eq!(
        &augmented.nodes()[..original.nodes().len()],
        original.nodes()
    );
    assert!(matches!(
        decide_preprocessed(&original, &budget(), &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn both_boolean_constants_get_distinct_fresh_ids() {
    let mut fx = Fx::new(&[("x", W), ("y", W), ("unused", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let negated = fx.not(atom);
    let other = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[atom, negated])
        .unwrap();
    let original = fx.finish(&[atom, other]);
    let augmented = original.with_boolean_constants(&control()).unwrap();
    assert_eq!(augmented.nodes().len(), original.nodes().len() + 2);
    assert_eq!(
        augmented
            .nodes()
            .iter()
            .map(|node| node.id)
            .collect::<FxHashSet<_>>()
            .len(),
        augmented.nodes().len()
    );
    assert!(matches!(
        decide_preprocessed(&original, &budget(), &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn later_rhs_keeps_argument_source_order() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let use_x = fx.add(x, one);
    let use_y = fx.add(y, one);
    let goal = fx.equal(use_x, use_y);
    let two = fx.const_(2);
    let three = fx.const_(3);
    let rhs = fx.add(two, three);
    let definition = fx.equal(x, rhs);
    let original = fx.finish(&[goal, definition]);
    let (_, image) = original
        .substitute(
            &FxHashMap::from_iter([(x, rhs)]),
            &FxHashSet::from_iter([1]),
            &control(),
        )
        .unwrap();
    let position = |id| {
        original
            .nodes()
            .iter()
            .position(|node| node.id == id)
            .unwrap()
    };
    assert!(image[position(two)] < image[position(three)]);
    assert!(image[position(three)] < image[position(rhs)]);
    assert!(image[position(rhs)] < image[position(use_x)]);
}

#[test]
fn substitution_visits_a_shared_dag_once() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let mut rhs = fx.var("y");
    for _ in 0..64 {
        rhs = fx.add(rhs, rhs);
    }
    let goal = fx.equal(x, rhs);
    let original = fx.finish(&[goal]);
    let polls = std::cell::Cell::new(0usize);
    let bounded = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let count = polls.get();
            polls.set(count + 1);
            if count >= 32 {
                std::time::Duration::from_secs(1)
            } else {
                std::time::Duration::ZERO
            }
        },
    );
    assert!(original
        .substitute(
            &FxHashMap::from_iter([(x, rhs)]),
            &FxHashSet::from_iter([0]),
            &bounded
        )
        .is_ok());
}
