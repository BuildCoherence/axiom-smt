use super::super::{Aig, AigLit, NodeKind};

#[derive(Clone, Copy)]
struct Rules {
    absorption: bool,
    other: bool,
}

struct Replay {
    aig: Aig<'static>,
    rules: Rules,
    hits: [usize; 5],
}

impl Replay {
    fn new(rules: Rules) -> Self {
        Self {
            aig: Aig::new(),
            rules,
            hits: [0; 5],
        }
    }

    fn children(&self, edge: AigLit) -> Option<[AigLit; 2]> {
        match self.aig.node_kind(edge.node()) {
            NodeKind::And(a, b) => Some([a, b]),
            _ => None,
        }
    }

    fn reduced(&mut self, group: usize, edge: AigLit) -> AigLit {
        self.hits[group] += 1;
        edge
    }

    fn and(&mut self, mut a: AigLit, mut b: AigLit) -> AigLit {
        loop {
            if a == AigLit::TRUE || a == b {
                return b;
            }
            if b == AigLit::TRUE {
                return a;
            }
            if a == AigLit::FALSE || b == AigLit::FALSE || a == b.negate() {
                return AigLit::FALSE;
            }
            let left = self.children(a);
            let right = self.children(b);
            if self.rules.other {
                for (edge, child) in [
                    (b, left.filter(|_| !a.negated())),
                    (a, right.filter(|_| !b.negated())),
                ] {
                    if child.is_some_and(|children| children.contains(&edge.negate())) {
                        return self.reduced(0, AigLit::FALSE);
                    }
                }
                if let (Some(x), Some(y)) = (left, right) {
                    let complement = x.iter().any(|edge| y.contains(&edge.negate()));
                    if !a.negated() && !b.negated() && complement {
                        return self.reduced(0, AigLit::FALSE);
                    }
                }
                for (edge, child) in [
                    (b, left.filter(|_| a.negated())),
                    (a, right.filter(|_| b.negated())),
                ] {
                    if child.is_some_and(|children| children.contains(&edge.negate())) {
                        return self.reduced(1, edge);
                    }
                }
                if let (Some(x), Some(y)) = (left, right) {
                    let complement = x.iter().any(|edge| y.contains(&edge.negate()));
                    if a.negated() && !b.negated() && complement {
                        return self.reduced(1, b);
                    }
                    if b.negated() && !a.negated() && complement {
                        return self.reduced(1, a);
                    }
                }
            }
            if self.rules.absorption {
                if !a.negated() && left.is_some_and(|children| children.contains(&b)) {
                    return self.reduced(2, a);
                }
                if !b.negated() && right.is_some_and(|children| children.contains(&a)) {
                    return self.reduced(2, b);
                }
            }
            if self.rules.other {
                if let (Some([x, y]), Some([z, w])) = (left, right) {
                    if a.negated() && b.negated() {
                        if (x == z && y == w.negate()) || (x == w && y == z.negate()) {
                            return self.reduced(3, x.negate());
                        }
                        if (w == y && z == x.negate()) || (w == x && z == y.negate()) {
                            return self.reduced(3, w.negate());
                        }
                    }
                }
                let mut substitute = None;
                for symmetric in [false, true] {
                    for (is_left, edge, other, child, other_child) in
                        [(true, a, b, left, right), (false, b, a, right, left)]
                    {
                        if edge.negated() {
                            if let Some([x, y]) = child {
                                let contains = |value| {
                                    if symmetric {
                                        !other.negated()
                                            && other_child
                                                .is_some_and(|children| children.contains(&value))
                                    } else {
                                        value == other
                                    }
                                };
                                if contains(x) {
                                    substitute = Some((is_left, y.negate()));
                                    break;
                                }
                                if contains(y) {
                                    substitute = Some((is_left, x.negate()));
                                    break;
                                }
                            }
                        }
                    }
                    if substitute.is_some() {
                        break;
                    }
                }
                if let Some((is_left, edge)) = substitute {
                    self.hits[4] += 1;
                    if is_left {
                        a = edge;
                    } else {
                        b = edge;
                    }
                    continue;
                }
                if let (Some(x), Some([y, z])) = (left, right) {
                    if !a.negated() && !b.negated() {
                        if x.contains(&y) {
                            self.hits[2] += 1;
                            b = z;
                            continue;
                        }
                        if x.contains(&z) {
                            self.hits[2] += 1;
                            b = y;
                            continue;
                        }
                    }
                }
            }
            return self.aig.and(a, b);
        }
    }

    fn run(original: &Aig, rules: Rules) -> Self {
        let mut replay = Self::new(rules);
        let mut mapped = vec![AigLit::FALSE];
        for &node in original.nodes.iter().skip(1) {
            let edge = match node {
                NodeKind::Input => replay.aig.new_input(),
                NodeKind::And(a, b) => {
                    let translated = |edge: AigLit| {
                        let value = mapped[edge.node() as usize];
                        if edge.negated() {
                            value.negate()
                        } else {
                            value
                        }
                    };
                    replay.and(translated(a), translated(b))
                }
                NodeKind::False => unreachable!(),
            };
            mapped.push(edge);
        }
        replay
    }

    fn json(&self) -> String {
        format!("{{\"nodes\":{},\"gates\":{},\"contradiction\":{},\"subsumption\":{},\"idempotence\":{},\"resolution\":{},\"substitution\":{}}}",
            self.aig.nodes.len() - 1, self.aig.gates.len(), self.hits[0], self.hits[1], self.hits[2], self.hits[3], self.hits[4])
    }
}

impl Aig<'_> {
    pub(crate) fn census_opportunity(&self) -> String {
        let absorption = Replay::run(
            self,
            Rules {
                absorption: true,
                other: false,
            },
        )
        .json();
        let other = Replay::run(
            self,
            Rules {
                absorption: false,
                other: true,
            },
        )
        .json();
        let all = Replay::run(
            self,
            Rules {
                absorption: true,
                other: true,
            },
        )
        .json();
        format!("{{\"original_nodes\":{},\"original_gates\":{},\"absorption\":{absorption},\"other\":{other},\"all\":{all}}}", self.nodes.len()-1, self.gates.len())
    }
}

#[test]
fn elementary_replay_preserves_every_allocated_node() {
    let mut original = Aig::new();
    let a = original.new_input();
    let b = original.new_input();
    let ab = original.and(a, b);
    original.and(a, ab);
    let replay = Replay::run(
        &original,
        Rules {
            absorption: false,
            other: false,
        },
    );
    assert_eq!(
        format!("{:?}", replay.aig.nodes),
        format!("{:?}", original.nodes)
    );
}

#[test]
fn absorption_saves_the_outer_gate_and_keeps_built_children() {
    let mut original = Aig::new();
    let a = original.new_input();
    let b = original.new_input();
    let ab = original.and(a, b);
    let outer = original.push_node(NodeKind::And(a, ab)).unwrap();
    original.gates.insert((a, ab), outer);
    let replay = Replay::run(
        &original,
        Rules {
            absorption: true,
            other: false,
        },
    );
    assert_eq!(replay.aig.nodes.len(), original.nodes.len() - 1);
    assert_eq!(replay.hits[2], 1);
    assert!(original
        .census_opportunity()
        .contains("\"original_nodes\":4"));
}

#[test]
fn each_two_level_reduction_preserves_all_assignments() {
    fn value(aig: &Aig, edge: AigLit, bits: usize) -> bool {
        let mut values = vec![false];
        let mut input = 0;
        for kind in aig.nodes.iter().skip(1) {
            values.push(match *kind {
                NodeKind::Input => {
                    let bit = bits & (1 << input) != 0;
                    input += 1;
                    bit
                }
                NodeKind::And(a, b) => {
                    (values[a.node() as usize] ^ a.negated())
                        && (values[b.node() as usize] ^ b.negated())
                }
                NodeKind::False => unreachable!(),
            });
        }
        values[edge.node() as usize] ^ edge.negated()
    }
    let mut covered = [0; 5];
    for mode in 0..3 {
        let mut replay = Replay::new(Rules {
            absorption: mode != 1,
            other: mode != 0,
        });
        let inputs: Vec<_> = (0..3).map(|_| replay.aig.new_input()).collect();
        let mut edges = inputs.clone();
        edges.extend(inputs.iter().map(|edge| edge.negate()));
        for &a in &inputs {
            for &b in &inputs {
                if a != b {
                    for (x, y) in [(a, b), (a, b.negate()), (a.negate(), b)] {
                        let edge = replay.aig.and(x, y);
                        edges.extend([edge, edge.negate()]);
                    }
                }
            }
        }
        for &a in &edges {
            for &b in &edges {
                let expected: Vec<_> = (0..8)
                    .map(|bits| value(&replay.aig, a, bits) && value(&replay.aig, b, bits))
                    .collect();
                let result = replay.and(a, b);
                for (bits, expected) in expected.into_iter().enumerate() {
                    assert_eq!(
                        value(&replay.aig, result, bits),
                        expected,
                        "mode={mode} a={a:?} b={b:?}"
                    );
                }
            }
        }
        for (total, count) in covered.iter_mut().zip(replay.hits) {
            *total += count;
        }
    }
    assert!(covered.iter().all(|&count| count > 0), "{covered:?}");
}
