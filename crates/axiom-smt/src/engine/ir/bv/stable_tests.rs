use super::*;
use crate::query::CheckLimits;
use crate::term::Context;

/// One capture of `x * y = 6` over 4-bit words, its variables named by `names`, after `padding`
/// unrelated declarations that shift the capture's numbering.
struct Capture {
    problem: BvProblem,
    names: FxHashMap<Declaration, &'static str>,
}

fn capture(names: [&'static str; 2], padding: usize) -> Capture {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    for index in 0..padding {
        let declaration = context.declare(format!("p{index}"), &[], word).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap();
    }
    let mut declared = FxHashMap::default();
    let [x, y] = names.map(|name| {
        let declaration = context.declare(name, &[], word).unwrap();
        declared.insert(declaration, name);
        arena.intern_bv_variable(&context, declaration).unwrap()
    });
    let bits: Vec<_> = (0..4).map(|bit| 6 >> bit & 1 == 1).collect();
    let six = arena.intern_bv_constant(word, &bits).unwrap();
    let product = arena.intern_bv_multiply(x, y).unwrap();
    let root = arena.intern_bv_equal(product, six).unwrap();
    Capture {
        problem: arena.freeze_bv_problem(&[root]).unwrap(),
        names: declared,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn renumber(ids: &mut StableBvIds<&'static str>, capture: &Capture) -> (BvProblem, Vec<IrId>) {
    let (problem, image) = ids
        .renumber(
            &capture.problem,
            |declaration| capture.names.get(&declaration).copied(),
            &control(),
        )
        .unwrap()
        .unwrap();
    let mapped = capture
        .problem
        .nodes()
        .iter()
        .map(|node| image[&node.id])
        .collect();
    (problem, mapped)
}

#[test]
fn two_captures_of_one_structure_share_stable_identities() {
    let mut ids = StableBvIds::try_new().unwrap();
    let (first, first_image) = renumber(&mut ids, &capture(["x", "y"], 0));
    let known = ids.keys.len();
    let (second, second_image) = renumber(&mut ids, &capture(["x", "y"], 3));
    assert_eq!(ids.keys.len(), known);
    assert_eq!(first_image, second_image);
    assert_eq!(first.roots(), second.roots());
    assert_eq!(
        first.nodes().iter().map(|node| node.id).collect::<Vec<_>>(),
        second
            .nodes()
            .iter()
            .map(|node| node.id)
            .collect::<Vec<_>>()
    );
    assert!(first.atoms().is_empty());
}

#[test]
fn variables_of_distinct_identities_stay_distinct() {
    let mut ids = StableBvIds::try_new().unwrap();
    let (first, _) = renumber(&mut ids, &capture(["x", "y"], 0));
    let (second, _) = renumber(&mut ids, &capture(["x", "z"], 0));
    assert_ne!(first.roots()[0].node, second.roots()[0].node);
}

#[test]
fn constants_of_different_bits_or_widths_stay_distinct() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let [narrow, wide] = [4, 8].map(|width| arena.intern_bv_sort(&mut context, width).unwrap());
    let roots: Vec<_> = [(narrow, 4, 6), (narrow, 4, 5), (wide, 8, 6)]
        .into_iter()
        .map(|(sort, width, value)| {
            let bits: Vec<_> = (0..width).map(|bit| value >> bit & 1 == 1).collect();
            let constant = arena.intern_bv_constant(sort, &bits).unwrap();
            arena.intern_bv_equal(constant, constant).unwrap()
        })
        .collect();
    let problem = arena.freeze_bv_problem(&roots).unwrap();
    let mut ids = StableBvIds::<&'static str>::try_new().unwrap();
    let (renumbered, _) = ids
        .renumber(&problem, |_| None, &control())
        .unwrap()
        .unwrap();
    let constants: FxHashSet<_> = renumbered
        .nodes()
        .iter()
        .filter(|node| matches!(node.kind, IrKind::BitVector(BvKind::Constant(_))))
        .map(|node| node.id)
        .collect();
    assert_eq!(constants.len(), 3);
}

#[test]
fn a_variable_without_an_identity_refuses_the_problem() {
    let capture = capture(["x", "y"], 0);
    let mut ids = StableBvIds::try_new().unwrap();
    let refused = ids
        .renumber(
            &capture.problem,
            |declaration| {
                capture
                    .names
                    .get(&declaration)
                    .filter(|&&name| name == "x")
                    .copied()
            },
            &control(),
        )
        .unwrap();
    assert!(refused.is_none());
}

#[test]
fn a_capture_local_node_kind_refuses_the_problem() {
    let capture = capture(["x", "y"], 0);
    let mut problem = capture.problem.clone();
    let mut nodes = problem.nodes.to_vec();
    let index = nodes
        .iter()
        .position(|node| matches!(node.kind, IrKind::BitVector(BvKind::Multiply)))
        .unwrap();
    nodes[index].kind = IrKind::Forall;
    problem.nodes = nodes.into();
    let mut ids = StableBvIds::try_new().unwrap();
    let refused = ids
        .renumber(
            &problem,
            |declaration| capture.names.get(&declaration).copied(),
            &control(),
        )
        .unwrap();
    assert!(refused.is_none());
}

#[test]
fn a_constant_without_bits_refuses_the_problem() {
    let capture = capture(["x", "y"], 0);
    let mut problem = capture.problem.clone();
    let mut nodes = problem.nodes.to_vec();
    let index = nodes
        .iter()
        .position(|node| matches!(node.kind, IrKind::BitVector(BvKind::Constant(_))))
        .unwrap();
    nodes[index].constant = None;
    problem.nodes = nodes.into();
    let mut ids = StableBvIds::try_new().unwrap();
    let refused = ids
        .renumber(
            &problem,
            |declaration| capture.names.get(&declaration).copied(),
            &control(),
        )
        .unwrap();
    assert!(refused.is_none());
}

#[test]
fn a_root_outside_the_problem_refuses_it() {
    let foreign = capture(["x", "y"], 0).problem.roots()[0];
    let capture = capture(["x", "y"], 0);
    let mut problem = capture.problem.clone();
    problem.roots = Box::new([foreign]);
    let mut ids = StableBvIds::try_new().unwrap();
    let refused = ids
        .renumber(
            &problem,
            |declaration| capture.names.get(&declaration).copied(),
            &control(),
        )
        .unwrap();
    assert!(refused.is_none());
}

#[test]
fn a_stopped_check_stops_the_renumbering() {
    let capture = capture(["x", "y"], 0);
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    let mut ids = StableBvIds::try_new().unwrap();
    assert!(ids
        .renumber(
            &capture.problem,
            |declaration| capture.names.get(&declaration).copied(),
            &CheckControl::new(&limits),
        )
        .is_err());
}
