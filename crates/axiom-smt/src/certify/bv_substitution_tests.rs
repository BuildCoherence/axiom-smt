use super::*;
use crate::certify::bv_roots::NodeView;
use crate::query::{CancellationToken, CheckLimits};

const WORK: usize = 100_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Variable(u8),
    Constant,
    Equal,
    Not,
    Add,
    Subtract,
    Multiply,
    Negate,
    Or,
    Ite,
    Distinct,
    Compare,
    Shift,
}

#[derive(Clone)]
struct Node {
    id: u32,
    epoch: u64,
    kind: Kind,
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

impl Problem {
    fn new(width: u32) -> Self {
        Self {
            epoch: 7,
            nodes: Vec::new(),
            roots: Vec::new(),
            widths: vec![(1, width)],
            atoms: Vec::new(),
        }
    }

    fn node(&mut self, kind: Kind, arguments: &[u32], width: Option<u32>) -> u32 {
        let id = self.nodes.len() as u32;
        self.nodes.push(Node {
            id,
            epoch: self.epoch,
            kind,
            sort: u8::from(width.is_some()),
            width,
            arguments: arguments.to_vec(),
            constant: (kind == Kind::Constant).then(|| vec![false; width.unwrap() as usize]),
        });
        id
    }

    fn root(&mut self, id: u32) -> Root<u32> {
        let root = Root {
            ordinal: self.roots.len() as u32,
            node: id,
        };
        self.roots.push(root);
        root
    }

    fn atoms(&mut self) {
        self.atoms.clear();
        for node in &self.nodes {
            let atom = match node.kind {
                Kind::Equal if node.arguments.len() == 2 => {
                    Atom::Equality(node.arguments[0], node.arguments[1])
                }
                Kind::Variable(_) | Kind::Distinct | Kind::Compare if node.width.is_none() => {
                    Atom::Boolean(node.id)
                }
                _ => continue,
            };
            if !self.atoms.iter().any(|entry| entry.2 == atom) {
                self.atoms.push((self.epoch, self.atoms.len() as u32, atom));
            }
        }
    }

    fn source_atoms(&mut self) {
        self.atoms();
        let mut unique = Vec::new();
        for (_, _, atom) in &self.atoms {
            let atom = match *atom {
                Atom::Equality(left, right) => Atom::Equality(left.min(right), left.max(right)),
                atom => atom,
            };
            if !unique.contains(&atom) {
                unique.push(atom);
            }
        }
        self.atoms = unique
            .into_iter()
            .enumerate()
            .map(|(index, atom)| (self.epoch, index as u32 * 3 + 2, atom))
            .collect();
    }
}

impl ProblemView for &Problem {
    type Id = u32;
    type Kind = Kind;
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
    fn node(&self, position: usize) -> Option<NodeView<'_, u32, Kind, u8>> {
        self.nodes.get(position).map(|node| NodeView {
            id: node.id,
            kind: NodeKind::Other(node.kind),
            sort: node.sort,
            width: node.width,
            arguments: &node.arguments,
            constant: node.constant.as_deref(),
        })
    }
    fn width_count(&self) -> usize {
        self.widths.len()
    }
    fn width(&self, position: usize) -> Option<(u8, u32)> {
        self.widths.get(position).copied()
    }
    fn root_count(&self) -> usize {
        self.roots.len()
    }
    fn root(&self, position: usize) -> Option<Root<u32>> {
        self.roots.get(position).copied()
    }
    fn atom_count(&self) -> usize {
        self.atoms.len()
    }
    fn atom(&self, position: usize) -> Option<Self::Atom> {
        self.atoms.get(position).copied()
    }
}

impl RewriteView for &Problem {
    fn word_opcode(&self, position: usize) -> WordOpcode {
        match self.nodes[position].kind {
            Kind::Add => WordOpcode::Add,
            Kind::Negate => WordOpcode::Negate,
            Kind::Multiply => WordOpcode::Multiply,
            Kind::Constant => WordOpcode::Constant,
            Kind::Shift => WordOpcode::Shl,
            _ => WordOpcode::Other,
        }
    }
    fn shape(&self, position: usize) -> Shape {
        match self.nodes[position].kind {
            Kind::Variable(_) => Shape::Variable,
            Kind::Equal => Shape::Equal,
            Kind::Not => Shape::Not,
            Kind::Distinct | Kind::Compare => Shape::Atom,
            _ => Shape::Other,
        }
    }
    fn node_epoch(&self, position: usize) -> Option<u64> {
        self.nodes.get(position).map(|node| node.epoch)
    }
    fn atom_entry(&self, position: usize) -> Option<(u64, u32, Atom<u32>)> {
        self.atoms.get(position).copied()
    }
}

struct Fixture {
    source: Problem,
    target: Problem,
    definitions: Vec<SubstitutionDefinition<u32>>,
    image: Vec<usize>,
}

impl Fixture {
    fn group(&self) -> SubstitutionGroup<'_, u32> {
        SubstitutionGroup {
            epoch: self.source.epoch,
            roots: &self.source.roots,
            definitions: &self.definitions,
            word_redirects: &[],
            image: &self.image,
        }
    }

    fn check(&self) -> Result<(), Error> {
        check_substitution(
            &self.source,
            &self.target,
            &self.group(),
            &CheckControl::new(&CheckLimits::default()),
            WORK,
        )
    }
}

fn constant(width: u32, reverse: bool) -> Fixture {
    let mut source = Problem::new(width);
    source.node(Kind::Variable(0), &[], Some(width));
    source.node(Kind::Variable(1), &[], Some(width));
    source.node(Kind::Constant, &[], Some(width));
    source.node(Kind::Equal, if reverse { &[2, 0] } else { &[0, 2] }, None);
    source.node(Kind::Equal, &[1, 0], None);
    source.node(Kind::Not, &[4], None);
    let premise = source.root(3);
    source.root(5);
    source.source_atoms();
    let mut target = Problem::new(width);
    target.node(Kind::Variable(1), &[], Some(width));
    target.node(Kind::Constant, &[], Some(width));
    target.node(Kind::Equal, &[1, 1], None);
    target.node(Kind::Equal, &[0, 1], None);
    target.node(Kind::Not, &[3], None);
    target.root(4);
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 0,
            rhs: 2,
        }],
        image: vec![1, 0, 1, 2, 3, 4],
    }
}

fn chain(second_rhs: u32) -> Fixture {
    let mut source = Problem::new(4);
    source.node(Kind::Variable(0), &[], Some(4));
    source.node(Kind::Variable(1), &[], Some(4));
    source.node(Kind::Constant, &[], Some(4));
    source.node(Kind::Equal, &[0, 1], None);
    source.node(Kind::Equal, &[1, second_rhs], None);
    source.node(Kind::Equal, &[0, 2], None);
    source.node(Kind::Not, &[5], None);
    let first = source.root(3);
    let second = source.root(4);
    source.root(6);
    source.source_atoms();
    let mut target = Problem::new(4);
    target.node(Kind::Constant, &[], Some(4));
    target.node(Kind::Equal, &[0, 0], None);
    target.node(Kind::Not, &[1], None);
    target.root(2);
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![
            SubstitutionDefinition {
                premise: first,
                variable: 0,
                rhs: 1,
            },
            SubstitutionDefinition {
                premise: second,
                variable: 1,
                rhs: second_rhs,
            },
        ],
        image: vec![0, 0, 0, 1, 1, 1, 2],
    }
}

#[test]
fn grouped_substitution_accepts_both_orientations_and_registered_word_widths() {
    for width in [1, 4, 130] {
        for reverse in [false, true] {
            assert_eq!(constant(width, reverse).check(), Ok(()));
        }
    }
    assert_eq!(chain(2).check(), Ok(()));
}

#[test]
fn product_free_word_definitions_reject_forged_rewrite_payloads() {
    for width in [4, 65] {
        for reverse in [false, true] {
            for fault in 0..6 {
                let mut fixture = constant(width, reverse);
                fixture.source.nodes[2].kind = Kind::Add;
                fixture.source.nodes[2].arguments = vec![1, 1];
                fixture.source.nodes[2].constant = None;
                fixture.target.nodes[1].kind = Kind::Add;
                fixture.target.nodes[1].arguments = vec![0, 0];
                fixture.target.nodes[1].constant = None;
                assert_eq!(fixture.check(), Ok(()));
                match fault {
                    0 => fixture.target.nodes[1].kind = Kind::Subtract,
                    1 => fixture.definitions[0].premise = fixture.source.roots[1],
                    2 => fixture.image[0] = 0,
                    3 => fixture.target.nodes[1].width = Some(width + 1),
                    4 => fixture.target.roots.clear(),
                    5 => fixture.definitions[0].rhs = 1,
                    _ => unreachable!(),
                }
                assert!(
                    fixture.check().is_err(),
                    "width {width}, reverse {reverse}, fault {fault}"
                );
            }
        }
    }
}

#[test]
fn additive_cancellation_checks_original_operators_constants_and_exact_images() {
    for width in [4, 65] {
        for negative in 0..3 {
            for order in 0..4 {
                for nested in [false, true] {
                    let mut source = Problem::new(width);
                    source.node(Kind::Variable(0), &[], Some(width));
                    source.node(Kind::Variable(1), &[], Some(width));
                    source.node(Kind::Constant, &[], Some(width));
                    source.nodes[2].constant = Some(vec![true; width as usize]);
                    source.node(Kind::Constant, &[], Some(width));
                    match negative {
                        0 => source.node(Kind::Negate, &[0], Some(width)),
                        1 => source.node(Kind::Multiply, &[0, 2], Some(width)),
                        _ => source.node(Kind::Multiply, &[2, 0], Some(width)),
                    };
                    source.node(
                        Kind::Add,
                        if order & 1 == 0 { &[1, 0] } else { &[0, 1] },
                        Some(width),
                    );
                    let (a, b) = if nested { (5, 4) } else { (0, 4) };
                    let arguments = if order & 2 == 0 { [a, b] } else { [b, a] };
                    source.node(Kind::Add, &arguments, Some(width));
                    let rhs = if nested { 1 } else { 3 };
                    source.node(Kind::Equal, &[6, rhs], None);
                    source.node(Kind::Not, &[7], None);
                    source.root(8);
                    source.source_atoms();
                    let mut target = source.clone();
                    target.nodes.remove(6);
                    target.nodes[6].arguments = vec![rhs, rhs];
                    target.nodes[7].arguments = vec![6];
                    for (id, node) in target.nodes.iter_mut().enumerate() {
                        node.id = id as u32;
                    }
                    target.roots[0].node = 7;
                    target.atoms();
                    let image = vec![0, 1, 2, 3, 4, 5, rhs as usize, 6, 7];
                    let redirects = vec![(6, rhs)];
                    for fault in 0..7 {
                        let mut from = source.clone();
                        let mut to = target.clone();
                        let mut map = image.clone();
                        let mut words = redirects.clone();
                        match fault {
                            0 => {}
                            1 => map[6] = 0,
                            2 => words[0].1 = 0,
                            3 if negative > 0 => {
                                from.nodes[2].constant.as_mut().unwrap()[0] = false;
                                to.nodes[2].constant.as_mut().unwrap()[0] = false;
                            }
                            3 => {
                                from.nodes[4].kind = Kind::Subtract;
                                to.nodes[4].kind = Kind::Subtract;
                            }
                            4 => {
                                let index = if nested { 5 } else { 6 };
                                from.nodes[index].kind = Kind::Subtract;
                                if nested {
                                    to.nodes[index].kind = Kind::Subtract;
                                }
                            }
                            5 => to.roots.clear(),
                            6 => words.push(words[0]),
                            _ => unreachable!(),
                        }
                        let group = SubstitutionGroup {
                            epoch: from.epoch,
                            roots: &from.roots,
                            definitions: &[],
                            word_redirects: &words,
                            image: &map,
                        };
                        let result = check_substitution(
                            &from,
                            &to,
                            &group,
                            &CheckControl::new(&CheckLimits::default()),
                            WORK,
                        );
                        assert_eq!(result.is_ok(), fault == 0, "width {width}, negative {negative}, order {order}, nested {nested}, fault {fault}: {result:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn shared_rhs_nodes_and_repeated_premise_nodes_preserve_their_images() {
    let mut source = Problem::new(4);
    source.node(Kind::Variable(0), &[], Some(4));
    source.node(Kind::Variable(1), &[], Some(4));
    source.node(Kind::Constant, &[], Some(4));
    source.node(Kind::Multiply, &[1, 1], Some(4));
    source.node(Kind::Add, &[3, 3], Some(4));
    source.node(Kind::Equal, &[0, 4], None);
    source.node(Kind::Equal, &[0, 1], None);
    source.node(Kind::Not, &[6], None);
    let premise = source.root(5);
    source.root(7);
    source.root(5);
    source.source_atoms();
    let mut target = Problem::new(4);
    target.node(Kind::Variable(1), &[], Some(4));
    target.node(Kind::Constant, &[], Some(4));
    target.node(Kind::Multiply, &[0, 0], Some(4));
    target.node(Kind::Add, &[2, 2], Some(4));
    target.node(Kind::Equal, &[3, 3], None);
    target.node(Kind::Equal, &[3, 0], None);
    target.node(Kind::Not, &[5], None);
    target.root(6);
    target.root(4);
    target.atoms();
    let mut fixture = Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 0,
            rhs: 4,
        }],
        image: vec![3, 0, 1, 2, 3, 4, 5, 6],
    };
    assert_eq!(fixture.check(), Ok(()));
    fixture.target.roots[0].node = 4;
    fixture.target.roots[1].node = 6;
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
}

#[test]
fn boolean_variable_substitution_is_outside_the_word_rule() {
    let mut source = Problem::new(4);
    source.node(Kind::Variable(0), &[], Some(4));
    source.node(Kind::Variable(1), &[], Some(4));
    source.node(Kind::Variable(2), &[], None);
    source.node(Kind::Compare, &[0, 1], None);
    source.node(Kind::Equal, &[2, 3], None);
    source.node(Kind::Not, &[2], None);
    let premise = source.root(4);
    source.root(5);
    source.source_atoms();
    let mut target = Problem::new(4);
    target.node(Kind::Variable(0), &[], Some(4));
    target.node(Kind::Variable(1), &[], Some(4));
    target.node(Kind::Compare, &[0, 1], None);
    target.node(Kind::Equal, &[2, 2], None);
    target.node(Kind::Not, &[2], None);
    target.root(4);
    target.atoms();
    let fixture = Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 2,
            rhs: 3,
        }],
        image: vec![0, 1, 2, 2, 3, 4],
    };
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
}

#[test]
fn variable_cycle_cannot_manufacture_a_zero_assignment() {
    let fixture = chain(0);
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
}

#[test]
fn operator_cycles_and_self_occurrence_are_refused() {
    for operator in [Kind::Add, Kind::Multiply] {
        let mut source = Problem::new(4);
        source.node(Kind::Variable(0), &[], Some(4));
        source.node(Kind::Variable(1), &[], Some(4));
        source.node(Kind::Constant, &[], Some(4));
        source.node(operator, &[1, 2], Some(4));
        source.node(Kind::Subtract, &[0, 2], Some(4));
        source.node(Kind::Equal, &[0, 3], None);
        source.node(Kind::Equal, &[1, 4], None);
        let first = source.root(5);
        let second = source.root(6);
        source.source_atoms();
        let fixture = Fixture {
            target: source.clone(),
            image: (0..source.nodes.len()).collect(),
            source,
            definitions: vec![
                SubstitutionDefinition {
                    premise: first,
                    variable: 0,
                    rhs: 3,
                },
                SubstitutionDefinition {
                    premise: second,
                    variable: 1,
                    rhs: 4,
                },
            ],
        };
        assert_eq!(fixture.check(), Err(Error::InvalidRecord));
    }
    let mut fixture = constant(4, false);
    fixture.source.nodes[2].kind = Kind::Multiply;
    fixture.source.nodes[2].constant = None;
    fixture.source.nodes[2].arguments = vec![0, 0];
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
}

#[test]
fn negated_conditional_and_disjunctive_equalities_supply_no_definition() {
    for operator in [Kind::Not, Kind::Ite, Kind::Or] {
        let mut source = Problem::new(4);
        source.node(Kind::Variable(0), &[], Some(4));
        source.node(Kind::Variable(1), &[], Some(4));
        source.node(Kind::Constant, &[], Some(4));
        source.node(Kind::Constant, &[], Some(4));
        source.nodes[3].constant.as_mut().unwrap()[0] = true;
        source.node(Kind::Equal, &[0, 2], None);
        source.node(Kind::Equal, &[0, 3], None);
        source.node(Kind::Equal, &[1, 2], None);
        source.node(Kind::Variable(2), &[], None);
        let arguments: &[u32] = match operator {
            Kind::Not => &[4],
            Kind::Ite => &[7, 4, 5],
            Kind::Or => &[4, 6],
            _ => unreachable!(),
        };
        source.node(operator, arguments, None);
        source.root(8);
        if operator != Kind::Not {
            source.root(5);
        }
        source.source_atoms();
        let fixture = Fixture {
            target: source.clone(),
            image: (0..source.nodes.len()).collect(),
            source,
            definitions: vec![SubstitutionDefinition {
                premise: Root {
                    ordinal: 0,
                    node: 4,
                },
                variable: 0,
                rhs: 2,
            }],
        };
        assert_eq!(fixture.check(), Err(Error::InvalidRecord));
    }
}

#[test]
fn hidden_equalities_cannot_authorize_a_complete_forged_image() {
    for operator in [Kind::Not, Kind::Ite, Kind::Or] {
        let mut source = Problem::new(4);
        source.node(Kind::Variable(0), &[], Some(4));
        source.node(Kind::Variable(1), &[], Some(4));
        source.node(Kind::Constant, &[], Some(4));
        source.node(Kind::Constant, &[], Some(4));
        source.nodes[3].constant.as_mut().unwrap()[0] = true;
        source.node(Kind::Equal, &[0, 2], None);
        source.node(Kind::Equal, &[0, 3], None);
        source.node(Kind::Equal, &[1, 2], None);
        source.node(Kind::Variable(2), &[], None);
        let arguments: &[u32] = match operator {
            Kind::Not => &[4],
            Kind::Ite => &[7, 4, 5],
            Kind::Or => &[4, 6],
            _ => unreachable!(),
        };
        source.node(operator, arguments, None);
        source.root(8);
        if operator != Kind::Not {
            source.root(5);
        }
        source.source_atoms();

        let mut target = Problem::new(4);
        target.node(Kind::Constant, &[], Some(4));
        target.node(Kind::Variable(1), &[], Some(4));
        target.node(Kind::Constant, &[], Some(4));
        target.nodes[2].constant.as_mut().unwrap()[0] = true;
        target.node(Kind::Equal, &[0, 0], None);
        target.node(Kind::Equal, &[0, 2], None);
        target.node(Kind::Equal, &[1, 0], None);
        target.node(Kind::Variable(2), &[], None);
        let arguments: &[u32] = match operator {
            Kind::Not => &[3],
            Kind::Ite => &[6, 3, 4],
            Kind::Or => &[3, 5],
            _ => unreachable!(),
        };
        target.node(operator, arguments, None);
        target.root(7);
        if operator != Kind::Not {
            target.root(4);
        }
        target.atoms();
        let fixture = Fixture {
            source,
            target,
            definitions: vec![SubstitutionDefinition {
                premise: Root {
                    ordinal: 999,
                    node: 4,
                },
                variable: 0,
                rhs: 2,
            }],
            image: vec![0, 1, 0, 2, 3, 4, 5, 6, 7],
        };
        assert_eq!(fixture.check(), Err(Error::InvalidRecord), "{operator:?}");
    }
}

#[test]
fn distinct_cannot_authorize_an_equality_substitution() {
    let mut fixture = constant(4, false);
    fixture.source.nodes[3].kind = Kind::Distinct;
    fixture.source.nodes[4].arguments = vec![0, 2];
    fixture.source.source_atoms();
    fixture.target.nodes[2].kind = Kind::Distinct;
    fixture.target.nodes[3].arguments = vec![1, 1];
    fixture.target.atoms();
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
}

#[test]
fn a_redirected_variable_must_have_the_rhs_image() {
    let mut fixture = constant(4, false);
    fixture.target = fixture.source.clone();
    fixture.target.roots = vec![Root {
        ordinal: 0,
        node: 5,
    }];
    fixture.target.atoms();
    fixture.image = (0..fixture.source.nodes.len()).collect();
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
}

#[test]
fn a_later_bad_definition_and_duplicate_members_refuse_the_whole_group() {
    let mut fixture = constant(4, false);
    fixture.definitions.push(SubstitutionDefinition {
        premise: fixture.source.roots[1],
        variable: 1,
        rhs: 2,
    });
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
    fixture.definitions[1] = fixture.definitions[0];
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
    let mut fixture = constant(4, false);
    let repeated = fixture.source.root(3);
    fixture.definitions.push(SubstitutionDefinition {
        premise: repeated,
        variable: 0,
        rhs: 2,
    });
    assert_eq!(fixture.check(), Err(Error::InvalidRecord));
}

#[test]
fn scope_guard_must_name_current_ordered_roots() {
    let fixture = constant(4, false);
    let control = CheckControl::new(&CheckLimits::default());
    let wrong = [fixture.source.roots[1], fixture.source.roots[0]];
    let mut group = fixture.group();
    group.roots = &wrong;
    assert_eq!(
        check_substitution(&fixture.source, &fixture.target, &group, &control, WORK),
        Err(Error::InvalidRecord)
    );
    let mut group = fixture.group();
    group.epoch += 1;
    assert_eq!(
        check_substitution(&fixture.source, &fixture.target, &group, &control, WORK),
        Err(Error::InvalidRecord)
    );
    let current = [fixture.source.roots[1]];
    let mut source = fixture.source.clone();
    source.roots = current.to_vec();
    let mut group = fixture.group();
    group.roots = &current;
    assert_eq!(
        check_substitution(&source, &fixture.target, &group, &control, WORK),
        Err(Error::InvalidRecord)
    );
}

#[test]
fn a_forged_image_cannot_redirect_an_unselected_node_or_invent_a_target() {
    let mut fixture = constant(4, false);
    fixture.image[0] = 0;
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
    fixture.image[0] = 1;
    fixture.image[1] = 1;
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
    fixture.image[1] = 0;
    fixture.image.pop();
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
    fixture.image.push(4);
    fixture.target.node(Kind::Variable(3), &[], Some(4));
    assert_eq!(fixture.check(), Err(Error::InvalidTarget));
}

#[test]
fn roots_atoms_constants_and_declaration_identity_are_exact() {
    let fixture = constant(4, false);
    for mutation in 0..7 {
        let mut changed = constant(4, false);
        match mutation {
            0 => {
                changed.target.roots.clear();
            }
            1 => {
                changed.target.roots.push(Root {
                    ordinal: 1,
                    node: 4,
                });
            }
            2 => {
                changed.target.roots[0].ordinal = 1;
            }
            3 => {
                changed.target.atoms.pop();
            }
            4 => {
                changed.target.atoms[0].2 = Atom::Equality(0, 0);
            }
            5 => {
                changed.target.nodes[1].constant.as_mut().unwrap()[0] = true;
            }
            6 => {
                changed.target.nodes[0].kind = Kind::Variable(9);
            }
            _ => unreachable!(),
        }
        assert!(changed.check().is_err(), "mutation {mutation}");
    }
    assert_eq!(fixture.check(), Ok(()));
}

#[test]
fn canonical_source_atoms_allow_sparse_ids_but_refuse_changed_tables() {
    let fixture = constant(4, true);
    assert_eq!(fixture.source.atoms[0], (7, 2, Atom::Equality(0, 2)));
    assert_eq!(fixture.source.atoms[1], (7, 5, Atom::Equality(0, 1)));
    assert_eq!(fixture.check(), Ok(()));
    for mutation in 0..5 {
        let mut changed = constant(4, true);
        match mutation {
            0 => changed.source.atoms.swap(0, 1),
            1 => changed.source.atoms[1].1 = 2,
            2 => changed.source.atoms[0].0 += 1,
            3 => changed.source.atoms[0].2 = Atom::Equality(0, 1),
            4 => {
                changed.source.atoms.pop();
            }
            _ => unreachable!(),
        }
        assert_eq!(
            changed.check(),
            Err(Error::InvalidOriginal),
            "mutation {mutation}"
        );
    }
}

#[test]
fn malformed_word_premises_width_tables_and_topology_are_refused() {
    for mutation in 0..10 {
        let mut fixture = constant(4, false);
        match mutation {
            0 => {
                fixture.source.nodes[0].width = None;
                fixture.source.nodes[0].sort = 0;
            }
            1 => {
                fixture.source.nodes[0].arguments.push(2);
            }
            2 => {
                fixture.source.nodes[3].kind = Kind::Distinct;
            }
            3 => {
                fixture.source.nodes[3].arguments.push(1);
            }
            4 => {
                fixture.source.nodes[2].width = Some(8);
            }
            5 => {
                fixture.source.widths.clear();
            }
            6 => {
                fixture.source.widths.push((1, 4));
                fixture.target.widths.push((1, 4));
            }
            7 => {
                fixture.target.nodes[0].arguments.push(4);
            }
            8 => {
                fixture.source.nodes[0].epoch += 1;
            }
            9 => {
                fixture.target.nodes[1].id = 0;
            }
            _ => unreachable!(),
        }
        fixture.source.source_atoms();
        assert!(fixture.check().is_err(), "mutation {mutation}");
    }
}

#[test]
fn reported_work_is_the_exact_successful_limit() {
    let fixture = constant(4, false);
    let control = CheckControl::new(&CheckLimits::default());
    let spent = diagnostic_substitution_work(
        &fixture.source,
        &fixture.target,
        &fixture.group(),
        &control,
        WORK,
    )
    .unwrap();
    assert!(spent > 0);
    assert_eq!(
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &control,
            spent,
        ),
        Ok(())
    );
    assert_eq!(
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &control,
            spent - 1,
        ),
        Err(Error::WorkLimit { limit: spent - 1 })
    );
}

#[test]
fn limits_allocation_refusal_and_cancellation_supply_no_acceptance() {
    let fixture = constant(4, false);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &control,
            0
        ),
        Err(Error::WorkLimit { limit: 0 })
    );
    let allocation = crate::check_control::test_allocations::refusing_allocations_from(1, || {
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &control,
            WORK,
        )
    });
    assert_eq!(allocation, Err(Error::WorkLimit { limit: WORK }));
    let capped = crate::check_control::test_allocations::refusing_allocations_from(1, || {
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &control,
            usize::MAX,
        )
    });
    assert_eq!(
        capped,
        Err(Error::WorkLimit {
            limit: SUBSTITUTION_WORK_LIMIT
        })
    );
    assert_eq!(control.poll(), Ok(()));
    let token = CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        timeout: None,
    });
    token.cancel();
    assert!(matches!(
        check_substitution(
            &fixture.source,
            &fixture.target,
            &fixture.group(),
            &stopped,
            WORK
        ),
        Err(Error::Stopped(_))
    ));
}

/// A self-shift fixture: source X = X + Y (or X = Y + X), zero literal in the source,
/// definition Y -> zero, premise dropped by the producer. Both orientation forms are
/// accepted; every forged or mismatched payload is refused by the independent validator.
fn self_shift_fixture(width: u32, reversed: bool) -> Fixture {
    let mut source = Problem::new(width);
    source.node(Kind::Variable(0), &[], Some(width)); // 0 = x
    source.node(Kind::Variable(1), &[], Some(width)); // 1 = y
    source.node(Kind::Constant, &[], Some(width)); // 2 = zero literal
    source.node(Kind::Add, &[0, 1], Some(width)); // 3 = add x y
    source.node(Kind::Equal, if reversed { &[3, 0] } else { &[0, 3] }, None); // 4 = premise
    let premise = source.root(4);
    source.source_atoms();
    let mut target = Problem::new(width);
    target.node(Kind::Variable(0), &[], Some(width)); // 0 = x
    target.node(Kind::Constant, &[], Some(width)); // 1 = zero literal
    target.node(Kind::Add, &[0, 1], Some(width)); // 2 = add x zero
    target.node(Kind::Equal, if reversed { &[2, 0] } else { &[0, 2] }, None); // 3 = premise (dropped from the target roots)
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 1,
            rhs: 2,
        }],
        image: vec![0, 1, 1, 2, 3],
    }
}

#[test]
fn self_shift_definitions_are_checked_and_forged_paylods_are_refused() {
    let mut accepted = 0;
    for width in [1, 4, 130] {
        for reversed in [false, true] {
            for fault in 0..9 {
                let mut fixture = self_shift_fixture(width, reversed);
                let mut fault_target = fixture.target.clone();
                let mut fault_source = fixture.source.clone();
                match fault {
                    0 => {}
                    1 => {
                        // rhs must be a zero literal; set a stray bit.
                        let mut bits = vec![false; width as usize];
                        bits[0] = true;
                        fault_source.nodes[2].constant = Some(bits);
                        fault_target.nodes[1].constant = Some(vec![false; width as usize]);
                    }
                    2 => {
                        // Premise is not a self-shift equation; use the bare equality shape.
                        fault_source.nodes[4].kind = Kind::Equal;
                        fault_source.nodes[4].arguments = vec![0, 1];
                        fault_source.atoms.clear();
                        fault_target.nodes[3].arguments = vec![0, 1];
                        fault_target.atoms.clear();
                        fault_target.atoms();
                    }
                    3 => {
                        // x side must be a bare variable; use a constant instead.
                        fault_source.nodes[0].kind = Kind::Constant;
                        fault_source.nodes[0].arguments = vec![];
                        fault_source.nodes[0].constant = Some(vec![false; width as usize]);
                        fault_target.nodes[0].kind = Kind::Constant;
                        fault_target.nodes[0].arguments = vec![];
                        fault_target.nodes[0].constant = Some(vec![false; width as usize]);
                    }
                    4 => {
                        // add side must be an Add node.
                        fault_source.nodes[3].kind = Kind::Negate;
                        fault_source.nodes[3].arguments = vec![0];
                        fault_target.nodes[2].kind = Kind::Negate;
                        fault_target.nodes[2].arguments = vec![0];
                    }
                    5 => {
                        // y must be the non-x operand of the add; point the definition at the
                        // add node itself (not the other operand).
                        fixture.definitions[0].variable = 3;
                    }
                    6 => {
                        // Missing premise: the definition names a premise ordinal absent from the source roots.
                        fixture.definitions[0].premise.ordinal = 99;
                    }
                    7 => {
                        // Wrong width: the rhs zero literal carries a width inconsistent with the width table.
                        fault_source.nodes[2].width = Some(width.saturating_add(4));
                    }
                    _ => {
                        // Altered source: the add node is re-wired to reference the zero literal and y
                        // instead of x and y, so the self-shift pattern no longer matches.
                        fault_source.nodes[3].arguments = vec![1, 2];
                        fault_target.nodes[2].arguments = vec![1, 2];
                    }
                }
                let group = SubstitutionGroup {
                    epoch: fault_source.epoch,
                    roots: &fault_source.roots,
                    definitions: &fixture.definitions,
                    word_redirects: &[],
                    image: &fixture.image,
                };
                let result = check_substitution(
                    &fault_source,
                    &fault_target,
                    &group,
                    &CheckControl::new(&CheckLimits::default()),
                    WORK,
                );
                if fault == 0 {
                    assert_eq!(
                        result,
                        Ok(()),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                    accepted += 1;
                } else {
                    assert!(
                        result.is_err(),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                }
            }
        }
    }
    assert_eq!(accepted, 6);
}

/// A general common-addend fixture: source (a+b) = (a+c), definition b -> c.
fn general_addend_fixture(width: u32, reversed: bool) -> Fixture {
    let mut source = Problem::new(width);
    source.node(Kind::Variable(0), &[], Some(width)); // 0 = a
    source.node(Kind::Variable(1), &[], Some(width)); // 1 = b
    source.node(Kind::Variable(2), &[], Some(width)); // 2 = c
    source.node(Kind::Add, &[0, 1], Some(width)); // 3 = a+b
    source.node(Kind::Add, &[0, 2], Some(width)); // 4 = a+c
    source.node(Kind::Equal, if reversed { &[4, 3] } else { &[3, 4] }, None); // 5 = premise
    let premise = source.root(5);
    source.source_atoms();
    let mut target = Problem::new(width);
    target.node(Kind::Variable(0), &[], Some(width)); // 0 = a
    target.node(Kind::Variable(2), &[], Some(width)); // 1 = c
    target.node(Kind::Add, &[0, 1], Some(width)); // 2 = a+c
    target.node(Kind::Equal, &[2, 2], None); // 3 = premise (dropped from the target roots)
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 1,
            rhs: 2,
        }],
        image: vec![0, 1, 1, 2, 2, 3],
    }
}

/// A one-bit-shift-derived fixture: source (z << 1) = (z + x), definition z -> x.
fn shift_addend_fixture(width: u32, reversed: bool) -> Fixture {
    let mut source = Problem::new(width);
    source.node(Kind::Variable(0), &[], Some(width)); // 0 = z
    source.node(Kind::Variable(1), &[], Some(width)); // 1 = x
    source.node(Kind::Constant, &[], Some(width)); // 2 = constant 1
    source.nodes[2].constant = Some(
        std::iter::once(true)
            .chain(std::iter::repeat(false))
            .take(width as usize)
            .collect(),
    );
    source.node(Kind::Shift, &[0, 2], Some(width)); // 3 = z << 1
    source.node(Kind::Add, &[0, 1], Some(width)); // 4 = z + x
    source.node(Kind::Equal, if reversed { &[4, 3] } else { &[3, 4] }, None); // 5 = premise
    let premise = source.root(5);
    source.source_atoms();
    let mut target = Problem::new(width);
    target.node(Kind::Variable(1), &[], Some(width)); // 0 = x
    target.node(Kind::Constant, &[], Some(width)); // 1 = constant 1
    target.nodes[1].constant = Some(
        std::iter::once(true)
            .chain(std::iter::repeat(false))
            .take(width as usize)
            .collect(),
    );
    target.node(Kind::Shift, &[0, 1], Some(width)); // 2 = x << 1
    target.node(Kind::Add, &[0, 0], Some(width)); // 3 = x + x
    target.node(Kind::Equal, if reversed { &[3, 2] } else { &[2, 3] }, None); // 4 = premise (dropped from the target roots)
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![SubstitutionDefinition {
            premise,
            variable: 0,
            rhs: 1,
        }],
        image: vec![0, 0, 1, 2, 3, 4],
    }
}

#[test]
fn general_addend_definitions_are_checked_and_forged_payloads_are_refused() {
    let mut accepted = 0;
    for width in [1, 4, 130] {
        for reversed in [false, true] {
            for fault in 0..6 {
                let mut fixture = general_addend_fixture(width, reversed);
                let mut fault_target = fixture.target.clone();
                let mut fault_source = fixture.source.clone();
                match fault {
                    0 => {}
                    1 => {
                        // rhs must be the derivation remainder; point it at the common addend.
                        fixture.definitions[0].rhs = 0;
                    }
                    2 => {
                        // variable must be the derivation remainder; point it at the common addend.
                        fixture.definitions[0].variable = 0;
                    }
                    3 => {
                        // The common addend must be a literal Add operand; re-wire one side.
                        fault_source.nodes[3].kind = Kind::Subtract;
                        fault_source.nodes[3].arguments = vec![0, 1];
                        fault_target.nodes[2].kind = Kind::Subtract;
                        fault_target.nodes[2].arguments = vec![0, 1];
                    }
                    4 => {
                        // Missing premise: the definition names a premise ordinal absent from the source roots.
                        fixture.definitions[0].premise.ordinal = 99;
                    }
                    _ => {
                        // Altered source: re-wire the first side so the common addend no longer matches.
                        fault_source.nodes[3].arguments = vec![1, 2];
                        fault_target.nodes[2].arguments = vec![1, 2];
                    }
                }
                let group = SubstitutionGroup {
                    epoch: fault_source.epoch,
                    roots: &fault_source.roots,
                    definitions: &fixture.definitions,
                    word_redirects: &[],
                    image: &fixture.image,
                };
                let result = check_substitution(
                    &fault_source,
                    &fault_target,
                    &group,
                    &CheckControl::new(&CheckLimits::default()),
                    WORK,
                );
                if fault == 0 {
                    assert_eq!(
                        result,
                        Ok(()),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                    accepted += 1;
                } else {
                    assert!(
                        result.is_err(),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                }
            }
        }
    }
    assert_eq!(accepted, 6);
}

#[test]
fn shift_addend_definitions_are_checked_and_forged_payloads_are_refused() {
    let mut accepted = 0;
    for width in [1, 4, 130] {
        for reversed in [false, true] {
            for fault in 0..6 {
                let mut fixture = shift_addend_fixture(width, reversed);
                let mut fault_target = fixture.target.clone();
                let mut fault_source = fixture.source.clone();
                match fault {
                    0 => {}
                    1 => {
                        // rhs must be the derivation remainder; point it at the add node.
                        fixture.definitions[0].rhs = 4;
                    }
                    2 => {
                        // Shift constant must be exactly 1: use 3, or 0 at width 1.
                        let mut bits = vec![false; width as usize];
                        bits[0] = true;
                        if width > 1 {
                            bits[1] = true;
                        } else {
                            bits[0] = false;
                        }
                        fault_source.nodes[2].constant = Some(bits.clone());
                        fault_target.nodes[1].constant = Some(bits);
                    }
                    3 => {
                        // Premise is not a common-addend equation; use the bare equality shape.
                        fault_source.nodes[5].kind = Kind::Equal;
                        fault_source.nodes[5].arguments = vec![0, 1];
                        fault_source.atoms.clear();
                        fault_target.nodes[4].arguments = vec![0, 1];
                        fault_target.atoms.clear();
                        fault_target.atoms();
                    }
                    4 => {
                        // Shift constant must be exactly 1: use 2, or 0 at width 1.
                        let mut bits = vec![false; width as usize];
                        if width > 1 {
                            bits[1] = true;
                        }
                        fault_source.nodes[2].constant = Some(bits.clone());
                        fault_target.nodes[1].constant = Some(bits);
                    }
                    _ => {
                        // Missing premise: the definition names a premise ordinal absent from the source roots.
                        fixture.definitions[0].premise.ordinal = 99;
                    }
                }
                let group = SubstitutionGroup {
                    epoch: fault_source.epoch,
                    roots: &fault_source.roots,
                    definitions: &fixture.definitions,
                    word_redirects: &[],
                    image: &fixture.image,
                };
                let result = check_substitution(
                    &fault_source,
                    &fault_target,
                    &group,
                    &CheckControl::new(&CheckLimits::default()),
                    WORK,
                );
                if fault == 0 {
                    assert_eq!(
                        result,
                        Ok(()),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                    accepted += 1;
                } else {
                    assert!(
                        result.is_err(),
                        "width {width}, reversed {reversed}, fault {fault}: {result:?}"
                    );
                }
            }
        }
    }
    assert_eq!(accepted, 6);
}

/// A two-definition prior-alias fixture: source y = (z << 1) and y = (z + x).
/// The alias y -> shl(z,1) (a literal equality, checked first) is the authority
/// for the later z -> x general common-addend derivation ([z,z] vs [z,x]).
fn prior_alias_general_addend_fixture(width: u32, reversed: bool) -> Fixture {
    let mut source = Problem::new(width);
    source.node(Kind::Variable(0), &[], Some(width)); // 0 = y
    source.node(Kind::Variable(1), &[], Some(width)); // 1 = z
    source.node(Kind::Variable(2), &[], Some(width)); // 2 = x
    source.node(Kind::Constant, &[], Some(width)); // 3 = constant 1
    source.nodes[3].constant = Some(
        std::iter::once(true)
            .chain(std::iter::repeat(false))
            .take(width as usize)
            .collect(),
    );
    source.node(Kind::Shift, &[1, 3], Some(width)); // 4 = z << 1
    source.node(Kind::Add, &[1, 2], Some(width)); // 5 = z + x
    source.node(Kind::Equal, if reversed { &[4, 0] } else { &[0, 4] }, None); // 6 = y = (z << 1)
    source.node(Kind::Equal, if reversed { &[5, 0] } else { &[0, 5] }, None); // 7 = y = (z + x)
    let premise_y = source.root(6);
    let premise_z = source.root(7);
    source.source_atoms();
    let mut target = Problem::new(width);
    target.node(Kind::Variable(2), &[], Some(width)); // 0 = x
    target.node(Kind::Constant, &[], Some(width)); // 1 = constant 1
    target.nodes[1].constant = Some(
        std::iter::once(true)
            .chain(std::iter::repeat(false))
            .take(width as usize)
            .collect(),
    );
    target.node(Kind::Shift, &[0, 1], Some(width)); // 2 = x << 1
    target.node(Kind::Add, &[0, 0], Some(width)); // 3 = x + x
    target.node(Kind::Equal, &[2, 2], None); // 4 = (x << 1) = (x << 1)
    target.node(Kind::Equal, if reversed { &[3, 2] } else { &[2, 3] }, None); // 5 = (x << 1) = (x + x)
    target.atoms();
    Fixture {
        source,
        target,
        definitions: vec![
            SubstitutionDefinition {
                premise: premise_y,
                variable: 0,
                rhs: 4,
            },
            SubstitutionDefinition {
                premise: premise_z,
                variable: 1,
                rhs: 2,
            },
        ],
        image: vec![2, 0, 0, 1, 2, 3, 4, 5],
    }
}

#[test]
fn prior_alias_general_addend_definitions_are_checked_and_forged_aliases_are_refused() {
    // Positive: the genuine alias is accepted, and the later z -> x derivation
    // (which needs the y -> shl alias) is validated too.
    for width in [1, 4, 130] {
        for reversed in [false, true] {
            let fixture = prior_alias_general_addend_fixture(width, reversed);
            assert_eq!(
                fixture.check(),
                Ok(()),
                "width {width}, reversed {reversed}"
            );
        }
    }

    // Forged variants, single width 4 (both orientations where meaningful);
    // the checker must refuse each one.
    for (fault, reversed) in [
        (1usize, false),
        (1, true),
        (2, false),
        (2, true),
        (3, false),
        (3, true),
        (4, false),
        (4, true),
        (5, false),
        (6, false),
    ] {
        let mut fixture = prior_alias_general_addend_fixture(4, reversed);
        match fault {
            1 => {
                // future alias: z -> x is validated before y -> shl(z,1) exists.
                fixture.definitions.swap(0, 1);
            }
            2 => {
                // missing alias (and pruned alias equivalent: the producer-pruned
                // alias is absent from the checker's definition list, so the
                // same refusal applies).
                fixture.definitions.retain(|d| d.premise.ordinal != 0);
            }
            3 => {
                let source_guard = fixture.source.node(Kind::Variable(3), &[], None);
                let guarded = fixture.source.node(Kind::Or, &[source_guard, 6], None);
                fixture.source.roots[0].node = guarded;
                fixture.definitions[0].premise = fixture.source.roots[0];
                let target_guard = fixture.target.node(Kind::Variable(3), &[], None);
                let target_guarded = fixture.target.node(Kind::Or, &[target_guard, 4], None);
                fixture
                    .image
                    .extend([target_guard as usize, target_guarded as usize]);
                fixture.source.source_atoms();
                fixture.target.atoms();
            }
            4 => {
                // forged RHS: the derivation remainder is x, not the shl node.
                fixture.definitions[1].rhs = 4;
            }
            5 => {
                // malformed Add child: widen x to a second width entry so the
                // child sort/width mismatch cannot pass. d1 is a literal fold,
                // so this must be refused at the add side.
                fixture.source.widths.push((2, 8));
                fixture.target.widths.push((2, 8));
                fixture.source.nodes[2].sort = 2;
                fixture.source.nodes[2].width = Some(8);
            }
            _ => {
                // malformed Shl child: shift the constant to a second width entry;
                // typed_nodes stays consistent but word_operation must refuse.
                fixture.source.widths.push((2, 8));
                fixture.target.widths.push((2, 8));
                fixture.source.nodes[3].sort = 2;
                fixture.source.nodes[3].width = Some(8);
                fixture.source.nodes[3].constant = Some(
                    std::iter::once(true)
                        .chain(std::iter::repeat(false))
                        .take(8)
                        .collect(),
                );
            }
        }
        let result = fixture.check();
        assert!(
            result.is_err(),
            "width 4, reversed {reversed}, fault {fault}: {result:?}"
        );
    }
}
