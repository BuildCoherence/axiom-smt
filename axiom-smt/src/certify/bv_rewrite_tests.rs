use super::*;
use crate::certify::bv_roots::NodeView;
use crate::query::CheckLimits;

const TEST_WORK: usize = 100_000;

#[derive(Clone)]
struct Node {
    id: u32,
    kind: NodeKind<u8>,
    shape: Shape,
    sort: u8,
    width: Option<u32>,
    arguments: Vec<u32>,
    constant: Option<Vec<bool>>,
}

#[derive(Clone)]
struct Problem {
    epoch: u64,
    nodes: Vec<Node>,
    roots: Vec<Root<u32>>,
    widths: Vec<(u8, u32)>,
    atoms: Vec<(u64, u32, Atom<u32>)>,
}

impl ProblemView for &Problem {
    type Id = u32;
    type Kind = u8;
    type Sort = u8;
    type Atom = (u64, u32, Atom<u32>);

    fn epoch(&self) -> u64 {
        self.epoch
    }
    fn bool_sort(&self) -> u8 {
        0
    }
    fn node_count(&self) -> usize {
        self.nodes.len()
    }
    fn node(&self, index: usize) -> Option<NodeView<'_, u32, u8, u8>> {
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
    fn width(&self, index: usize) -> Option<(u8, u32)> {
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
    fn atom(&self, index: usize) -> Option<Self::Atom> {
        self.atoms.get(index).copied()
    }
}

impl RewriteView for &Problem {
    fn shape(&self, index: usize) -> Shape {
        self.nodes[index].shape
    }
    fn node_epoch(&self, index: usize) -> Option<u64> {
        self.nodes.get(index).map(|_| self.epoch)
    }
    fn atom_entry(&self, index: usize) -> Option<(u64, u32, Atom<u32>)> {
        self.atoms.get(index).copied()
    }
}

fn root(ordinal: u32, node: u32) -> Root<u32> {
    Root { ordinal, node }
}

fn node(id: u32, shape: Shape, arguments: &[u32], width: Option<u32>) -> Node {
    let kind = NodeKind::Other(match shape {
        Shape::Variable => 1,
        Shape::Equal => 2,
        Shape::Not => 3,
        Shape::Atom => 4,
        Shape::Other => 5,
    });
    Node {
        id,
        kind,
        shape,
        sort: u8::from(width.is_some()),
        width,
        arguments: arguments.to_vec(),
        constant: None,
    }
}

fn boolean(id: u32, value: bool) -> Node {
    Node {
        kind: NodeKind::BoolConst(value),
        ..node(id, Shape::Other, &[], None)
    }
}

fn substitution() -> (Problem, Problem, Instance<u32>, Vec<usize>) {
    let constant = Node {
        constant: Some(vec![true, false]),
        ..node(20, Shape::Other, &[], Some(2))
    };
    let source = Problem {
        epoch: 7,
        nodes: vec![
            node(10, Shape::Variable, &[], Some(2)),
            constant.clone(),
            node(30, Shape::Equal, &[10, 20], None),
            node(40, Shape::Atom, &[10, 20], Some(2)),
            node(50, Shape::Equal, &[40, 20], None),
        ],
        roots: vec![root(0, 30), root(1, 50)],
        widths: vec![(1, 2)],
        atoms: vec![
            (7, 13, Atom::Equality(10, 20)),
            (7, 24, Atom::Equality(40, 20)),
        ],
    };
    let target = Problem {
        epoch: 7,
        nodes: vec![
            Node { id: 0, ..constant },
            node(1, Shape::Equal, &[0, 0], None),
            node(2, Shape::Atom, &[0, 0], Some(2)),
            node(3, Shape::Equal, &[2, 0], None),
        ],
        roots: vec![root(0, 3)],
        widths: vec![(1, 2)],
        atoms: vec![(7, 0, Atom::Equality(0, 0)), (7, 1, Atom::Equality(2, 0))],
    };
    let instance = Instance {
        rule: Rule::Substitution,
        premises: vec![source.roots[0]],
        guard: Guard {
            epoch: source.epoch,
            roots: source.roots.clone().into(),
        },
        variable: 10,
        rhs: 20,
        width: Some(2),
        value: None,
    };
    (source, target, instance, vec![0, 0, 1, 2, 3])
}

fn embedded() -> (Problem, Problem, Instance<u32>, Vec<usize>) {
    let source = Problem {
        epoch: 7,
        nodes: vec![
            node(0, Shape::Variable, &[], None),
            node(1, Shape::Variable, &[], None),
            node(2, Shape::Other, &[0, 1], None),
            boolean(3, true),
            boolean(4, false),
        ],
        roots: vec![root(0, 0), root(1, 2)],
        widths: vec![],
        atoms: vec![(7, 4, Atom::Boolean(0)), (7, 9, Atom::Boolean(1))],
    };
    let target = Problem {
        epoch: 7,
        nodes: vec![
            node(0, Shape::Variable, &[], None),
            boolean(1, true),
            node(2, Shape::Other, &[1, 0], None),
            boolean(3, false),
        ],
        roots: vec![root(0, 2)],
        widths: vec![],
        atoms: vec![(7, 0, Atom::Boolean(0))],
    };
    let instance = Instance {
        rule: Rule::Embedded,
        premises: vec![source.roots[0]],
        guard: Guard {
            epoch: source.epoch,
            roots: source.roots.clone().into(),
        },
        variable: 0,
        rhs: 0,
        width: None,
        value: Some(true),
    };
    (source, target, instance, vec![1, 0, 2, 1, 3])
}

fn checked(
    source: &Problem,
    target: &Problem,
    instance: &Instance<u32>,
    image: &[usize],
    rule: Rule,
) -> Result<(), Error> {
    check(
        source,
        target,
        std::slice::from_ref(instance),
        image,
        &CheckControl::new(&CheckLimits::default()),
        TEST_WORK,
        rule,
    )
}

#[test]
fn substitution_and_embedded_rederive_exact_typed_targets() {
    let (source, target, instance, image) = substitution();
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Ok(())
    );
    let (source, target, instance, image) = embedded();
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Embedded),
        Ok(())
    );
}

#[test]
fn rewrite_altered_constant_bit_is_refused() {
    let (source, mut target, instance, image) = substitution();
    target.nodes[0].constant.as_mut().unwrap()[0] = false;
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn rewrite_wrong_width_is_refused() {
    let (source, target, mut instance, image) = substitution();
    instance.width = Some(3);
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_rule_identity_is_bound_to_the_stage() {
    let (source, target, mut instance, image) = substitution();
    instance.rule = Rule::Embedded;
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_missing_premise_is_refused() {
    let (source, target, mut instance, image) = substitution();
    instance.premises.clear();
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_alien_guard_is_refused() {
    let (source, target, mut instance, image) = substitution();
    instance.guard.roots = vec![root(0, 30), root(1, 30)].into();
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_stale_epoch_is_refused() {
    let (source, target, mut instance, image) = substitution();
    instance.guard.epoch += 1;
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_boolean_polarity_is_rederived_from_its_premise() {
    let (source, target, mut instance, image) = embedded();
    instance.value = Some(false);
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Embedded),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn rewrite_extra_target_node_is_refused() {
    let (source, mut target, instance, image) = substitution();
    target.nodes.push(node(4, Shape::Variable, &[], Some(2)));
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn rewrite_dropped_or_altered_atom_is_refused() {
    let (source, mut target, instance, image) = substitution();
    target.atoms[0].2 = Atom::Equality(2, 0);
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidTarget)
    );
    target.atoms.remove(0);
    assert_eq!(
        checked(&source, &target, &instance, &image, Rule::Substitution),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn rewrite_identity_preserves_original_atom_identities() {
    let (source, _, _, _) = substitution();
    let image: Vec<_> = (0..source.nodes.len()).collect();
    assert_eq!(
        check(
            &source,
            &source,
            &[],
            &image,
            &CheckControl::new(&CheckLimits::default()),
            TEST_WORK,
            Rule::Substitution
        ),
        Ok(())
    );
}

#[test]
fn augmentation_only_appends_missing_boolean_constants() {
    let (source, _, _, _) = substitution();
    let mut target = source.clone();
    target.nodes.extend([boolean(60, true), boolean(61, false)]);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        check_augmentation(&source, &target, &control, TEST_WORK),
        Ok(())
    );
    target.nodes[5].kind = NodeKind::BoolConst(false);
    assert_eq!(
        check_augmentation(&source, &target, &control, TEST_WORK),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn augmentation_altered_old_constant_is_refused() {
    let (source, _, _, _) = substitution();
    let mut target = source.clone();
    target.nodes[1].constant.as_mut().unwrap()[0] = false;
    assert_eq!(
        check_augmentation(
            &source,
            &target,
            &CheckControl::new(&CheckLimits::default()),
            TEST_WORK
        ),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn rewrite_work_exhaustion_is_not_acceptance() {
    let (source, target, instance, image) = substitution();
    assert_eq!(
        check(
            &source,
            &target,
            &[instance],
            &image,
            &CheckControl::new(&CheckLimits::default()),
            0,
            Rule::Substitution
        ),
        Err(Error::WorkLimit { limit: 0 })
    );
}
