use super::*;
use crate::certify::real_eval::{RealRoot, RealSymbol};
use crate::query::CheckLimits;

struct Arena(Vec<RealNode>);

impl Arena {
    fn new() -> Self {
        Self(vec![node(K::BoolLiteral(true), S::Boolean, &[])])
    }

    fn add(&mut self, kind: K, sort: S, args: &[u32]) -> u32 {
        let id = self.0.len() as u32;
        self.0.push(node(kind, sort, args));
        id
    }

    fn boolean(&mut self, value: bool) -> u32 {
        self.add(K::BoolLiteral(value), S::Boolean, &[])
    }

    fn integer(&mut self, value: i32) -> u32 {
        let id = self.add(K::IntNumeral, S::Int, &[]);
        self.0[id as usize].constant = Some(RealRational::from_parts(value.into(), 1.into()));
        id
    }

    fn variable(&mut self, symbol: u32, sort: S) -> u32 {
        self.add(K::Variable(symbol), sort, &[])
    }

    fn equal(&mut self, a: u32, b: u32) -> u32 {
        let (a, b) = pair(a, b);
        self.add(K::Equal, S::Boolean, &[a, b])
    }

    fn step(&self, from: u32, to: u32, rule: Rule) -> Step {
        Step { from, to, rule }
    }
}

fn node(kind: K, sort: S, args: &[u32]) -> RealNode {
    RealNode {
        kind,
        sort,
        args: args.into(),
        constant: None,
    }
}

fn fixture(arena: Arena, steps: Vec<Step>) -> (Originals, Rewritten) {
    let mut original = Originals::new();
    original.nodes = vec![arena.0[0].clone()];
    original.roots = vec![RealRoot {
        node: 0,
        position: 0,
    }];
    for item in &arena.0 {
        if let K::Variable(index) = item.kind {
            if index as usize == original.symbols.len() {
                original.symbols.push(RealSymbol {
                    name: format!("v{index}"),
                    result_sort: item.sort,
                    argument_sorts: Box::new([]),
                });
                original.symbol_ids.insert(index as usize, index);
            }
        }
    }
    let mut output = Originals::new();
    output.nodes = arena.0.clone();
    output.roots = original.roots.clone();
    output.symbols = original.symbols.clone();
    output.symbol_ids = original.symbol_ids.clone();
    let output_sources = (0..arena.0.len() as u32).collect();
    let proposal = Rewritten {
        originals: output,
        arena: arena.0,
        steps,
        mapped: vec![Mapping { raw: 0, result: 0 }],
        output_sources,
    };
    (original, proposal)
}

fn accepted(original: &Originals, proposal: Rewritten) -> bool {
    let control = CheckControl::new(&CheckLimits::default());
    check(original, proposal, &control, &mut 1_000_000, 4096).is_ok()
}

fn assert_step(arena: Arena, from: u32, to: u32, rule: Rule, valid: bool) {
    let step = arena.step(from, to, rule);
    let (original, proposal) = fixture(arena, vec![step]);
    assert_eq!(accepted(&original, proposal), valid);
}

#[test]
fn another_condition_cannot_supply_the_guard_of_a_switch() {
    let mut a = Arena::new();
    let b = a.variable(0, S::Boolean);
    let other = a.variable(1, S::Boolean);
    let one = a.integer(1);
    let two = a.integer(2);
    let input = a.add(K::Itte, S::Int, &[b, one, two]);
    let test = a.equal(input, one);
    let tree = a.add(K::Itte, S::Int, &[other, one, input]);
    assert_step(a, test, test, Rule::Guard { tree }, false);
}

#[test]
fn bypass_requires_a_proven_guard_and_excludes_both_arms() {
    for (target, forged, valid) in [
        (2, false, true),
        (2, true, false),
        (1, false, false),
        (3, false, false),
    ] {
        let mut a = Arena::new();
        let b = a.variable(0, S::Boolean);
        let one = a.integer(1);
        let two = a.integer(2);
        let three = a.integer(3);
        let input = a.add(K::Itte, S::Int, &[b, one, two]);
        let test = a.equal(input, one);
        let guard = if forged { a.boolean(true) } else { test };
        let tree = a.add(K::Itte, S::Int, &[guard, three, input]);
        let k = a.integer(target);
        let from = a.equal(tree, k);
        let to = a.equal(input, k);
        let steps = vec![
            a.step(test, guard, Rule::Guard { tree }),
            a.step(from, to, Rule::Bypass),
        ];
        let (original, proposal) = fixture(a, steps);
        assert_eq!(accepted(&original, proposal), valid);
    }
}

#[test]
fn syntax_helpers_distinguish_constants_and_order() {
    let mut a = Arena::new();
    let one = a.integer(1);
    let two = a.integer(2);
    assert!(!same_node(&a.0[one as usize], &a.0[two as usize]));
    let forward = node(K::Equal, S::Boolean, &[one, two]);
    let backward = node(K::Equal, S::Boolean, &[two, one]);
    assert!(!same_node(&forward, &backward));
    assert_eq!(number(&a.0[one as usize]), Some(ExactInteger::from(1)));
    assert_eq!(number(&forward), None);
    assert_eq!(pair(two, one), (one, two));
}

#[test]
fn junction_sorting_deduplicates_with_charged_work() {
    let control = CheckControl::new(&CheckLimits::default());
    for (input, expected) in [
        (vec![], vec![]),
        (vec![2], vec![2]),
        (vec![3, 1, 3, 2, 1], vec![1, 2, 3]),
    ] {
        let mut values = input;
        let mut remaining = 1000;
        let mut meter = Meter {
            control: &control,
            remaining: &mut remaining,
            bits: 4096,
        };
        sort_ids(&mut values, &mut meter).unwrap();
        assert_eq!(values, expected);
    }
    let mut values = vec![2];
    let mut remaining = 1;
    let mut meter = Meter {
        control: &control,
        remaining: &mut remaining,
        bits: 4096,
    };
    assert!(matches!(
        sort_ids(&mut values, &mut meter),
        Err(RewriteError::Incomplete)
    ));
}

#[test]
fn constant_rules_compute_exact_left_folds() {
    for (kind, args, expected) in [
        (K::Add, vec![7, 3, 2], 12),
        (K::Add, vec![7], 7),
        (K::Sub, vec![7, 3, 2], 2),
        (K::Mul, vec![7, 3, 2], 42),
        (K::UnaryMinus, vec![7], -7),
    ] {
        for valid in [true, false] {
            let mut a = Arena::new();
            let args: Vec<_> = args.iter().map(|&value| a.integer(value)).collect();
            let from = a.add(kind, S::Int, &args);
            let to = a.integer(expected + i32::from(!valid));
            assert_step(a, from, to, Rule::Constant, valid);
        }
    }
}

#[test]
fn boolean_rules_and_strengthening_negatives() {
    for kind in [K::And, K::Or] {
        for identity in [true, false] {
            let mut a = Arena::new();
            let p = a.variable(0, S::Boolean);
            let value = a.boolean(identity);
            let from = a.add(kind, S::Boolean, &[p, value, p]);
            let to = if identity == (kind == K::And) {
                p
            } else {
                value
            };
            assert_step(a, from, to, Rule::Boolean, true);
        }
        let mut a = Arena::new();
        let p = a.variable(0, S::Boolean);
        let q = a.variable(1, S::Boolean);
        let from = a.add(kind, S::Boolean, &[p, q]);
        assert_step(a, from, p, Rule::Boolean, false);
    }
    for (p, n, negate) in [(true, false, false), (false, true, true)] {
        let mut a = Arena::new();
        let c = a.variable(0, S::Boolean);
        let positive = a.boolean(p);
        let negative = a.boolean(n);
        let from = a.add(K::Itte, S::Boolean, &[c, positive, negative]);
        let to = if negate {
            a.add(K::Not, S::Boolean, &[c])
        } else {
            c
        };
        assert_step(a, from, to, Rule::Boolean, true);
    }
    let mut a = Arena::new();
    let p = a.variable(0, S::Boolean);
    let n = a.add(K::Not, S::Boolean, &[p]);
    let from = a.add(K::Not, S::Boolean, &[n]);
    assert_step(a, from, p, Rule::Boolean, true);
    let mut a = Arena::new();
    let p = a.variable(0, S::Boolean);
    let n = a.add(K::Not, S::Boolean, &[p]);
    let from = a.add(K::Or, S::Boolean, &[p, n]);
    assert_step(a, from, 0, Rule::Boolean, true);
}

#[test]
fn boolean_complement_requires_the_matching_positive_operand() {
    for kind in [K::And, K::Or] {
        let mut arena = Arena::new();
        let p = arena.variable(0, S::Boolean);
        let q = arena.variable(1, S::Boolean);
        let negative = arena.add(K::Not, S::Boolean, &[q]);
        let from = arena.add(kind, S::Boolean, &[p, negative]);
        let to = arena.boolean(kind == K::Or);
        assert_step(arena, from, to, Rule::Boolean, false);
    }
}

#[test]
fn equality_rules_preserve_values_and_orientation() {
    for equal in [true, false] {
        for valid in [true, false] {
            let mut a = Arena::new();
            let one = a.integer(1);
            let other = a.integer(if equal { 1 } else { 2 });
            let from = a.equal(one, other);
            let to = a.boolean(equal == valid);
            assert_step(a, from, to, Rule::Equality, valid);
        }
    }
    let mut a = Arena::new();
    let p = a.variable(0, S::Int);
    let q = a.variable(1, S::Int);
    let from = a.add(K::Equal, S::Boolean, &[q, p]);
    let to = a.equal(p, q);
    assert_step(a, from, to, Rule::Equality, true);
}

#[test]
fn nary_equality_requires_exact_positional_conjunction() {
    for extra in [false, true] {
        let mut a = Arena::new();
        let p = a.variable(0, S::Int);
        let q = a.variable(1, S::Int);
        let r = a.variable(2, S::Int);
        let from = a.add(K::Equal, S::Boolean, &[p, q, r]);
        let pq = a.equal(p, q);
        let pr = a.equal(p, r);
        let mut args = vec![pq, pr];
        if extra {
            args.push(a.boolean(false));
        }
        let to = a.add(K::And, S::Boolean, &args);
        assert_step(a, from, to, Rule::NaryEquality, !extra);
    }
    let mut a = Arena::new();
    let p = a.variable(0, S::Int);
    let q = a.variable(1, S::Int);
    let r = a.variable(2, S::Int);
    let from = a.add(K::Equal, S::Boolean, &[p, q, r]);
    let pq = a.equal(p, q);
    let pr = a.equal(p, r);
    let to = a.add(K::And, S::Boolean, &[pr, pq]);
    assert_step(a, from, to, Rule::NaryEquality, false);
}

#[test]
fn nary_equality_step_is_limited_to_integer_operands() {
    let mut a = Arena::new();
    let p = a.variable(0, S::Boolean);
    let q = a.variable(1, S::Boolean);
    let r = a.variable(2, S::Boolean);
    let from = a.add(K::Equal, S::Boolean, &[p, q, r]);
    let pq = a.equal(p, q);
    let pr = a.equal(p, r);
    let to = a.add(K::And, S::Boolean, &[pq, pr]);
    assert_step(a, from, to, Rule::NaryEquality, false);
}

#[test]
fn prune_derives_complete_leaf_sets() {
    for (leaf, query, answer) in [(1, 2, false), (1, 1, true)] {
        for valid in [true, false] {
            let mut a = Arena::new();
            let guard = a.variable(0, S::Boolean);
            let leaf = a.integer(leaf);
            let value = a.integer(query);
            let tree = a.add(K::Itte, S::Int, &[guard, leaf, leaf]);
            let from = a.equal(tree, value);
            let to = a.boolean(answer == valid);
            assert_step(a, from, to, Rule::Prune, valid);
        }
    }
}

#[test]
fn tree_value_preserves_guard_and_both_branches() {
    for wrong_guard in [false, true] {
        let mut a = Arena::new();
        let guard = a.variable(0, S::Boolean);
        let other = a.variable(1, S::Boolean);
        let one = a.integer(1);
        let two = a.integer(2);
        let tree = a.add(K::Itte, S::Int, &[guard, one, two]);
        let from = a.equal(tree, one);
        let positive = a.equal(one, one);
        let negative = a.equal(two, one);
        let to = a.add(
            K::Itte,
            S::Boolean,
            &[if wrong_guard { other } else { guard }, positive, negative],
        );
        assert_step(a, from, to, Rule::TreeValue, !wrong_guard);
    }
}

fn tree_tree(omit_common: bool) -> (Originals, Rewritten) {
    let mut a = Arena::new();
    let guard = a.variable(0, S::Boolean);
    let other_guard = a.variable(1, S::Boolean);
    let one = a.integer(1);
    let two = a.integer(2);
    let left = a.add(K::Itte, S::Int, &[guard, two, one]);
    let right = a.add(K::Itte, S::Int, &[other_guard, one, two]);
    let from = a.equal(left, right);
    let mut conjunctions = Vec::new();
    for value in [one, two].into_iter().take(if omit_common { 1 } else { 2 }) {
        let l = a.equal(left, value);
        let r = a.equal(right, value);
        conjunctions.push(a.add(K::And, S::Boolean, &[l, r]));
    }
    let to = a.add(K::Or, S::Boolean, &conjunctions);
    let step = a.step(from, to, Rule::TreeTree { conjunctions });
    fixture(a, vec![step])
}

#[test]
fn tree_tree_sorts_structural_leaves_and_rejects_omission() {
    for omitted in [false, true] {
        let (original, proposal) = tree_tree(omitted);
        assert_eq!(accepted(&original, proposal), !omitted);
    }
}

#[test]
fn omitted_common_value_removes_a_satisfying_assignment() {
    let (_, proposal) = tree_tree(true);
    let equality = &proposal.arena[proposal.steps[0].from as usize];
    let assignment = [true, false];
    let evaluate_tree = |id: u32| {
        let tree = &proposal.arena[id as usize];
        let condition = &proposal.arena[tree.args[0] as usize];
        let K::Variable(symbol) = condition.kind else {
            panic!("guard variable")
        };
        let branch = tree.args[if assignment[symbol as usize] { 1 } else { 2 }];
        proposal.arena[branch as usize]
            .constant
            .as_ref()
            .unwrap()
            .numerator()
            .clone()
    };
    let left = evaluate_tree(equality.args[0]);
    let right = evaluate_tree(equality.args[1]);
    assert_eq!(left, right);
    assert_eq!(left, rug::Integer::from(2));
    let Rule::TreeTree { conjunctions } = &proposal.steps[0].rule else {
        panic!("tree equality")
    };
    assert!(!conjunctions.iter().any(|&id| {
        let conjunction = &proposal.arena[id as usize];
        let equality = &proposal.arena[conjunction.args[0] as usize];
        let value = equality
            .args
            .iter()
            .find_map(|&id| proposal.arena[id as usize].constant.as_ref())
            .unwrap();
        &left == value.numerator() && &right == value.numerator()
    }));
}

#[test]
fn malformed_nodes_refuse_before_rules() {
    let mut cases = Vec::new();
    {
        let mut a = Arena::new();
        let p = a.variable(0, S::Boolean);
        let one = a.integer(1);
        let from = a.equal(p, one);
        cases.push((a, from, Rule::Prune));
    }
    {
        let mut a = Arena::new();
        let one = a.integer(1);
        let tree = a.add(K::Itte, S::Int, &[one, one, one]);
        let from = a.equal(tree, one);
        cases.push((a, from, Rule::Prune));
    }
    for kind in [K::Sub, K::Mul] {
        let mut a = Arena::new();
        let one = a.integer(1);
        let from = a.add(kind, S::Int, &[one]);
        cases.push((a, from, Rule::Constant));
    }
    for denominator in [2, -1] {
        let mut a = Arena::new();
        let from = a.integer(1);
        a.0[from as usize].constant = Some(RealRational::from_parts(1.into(), denominator.into()));
        cases.push((a, from, Rule::Equality));
    }
    {
        let mut a = Arena::new();
        let one = a.integer(1);
        a.0[one as usize].args = vec![0].into_boxed_slice();
        cases.push((a, one, Rule::Constant));
    }
    {
        let mut a = Arena::new();
        let boolean = a.boolean(false);
        a.0[boolean as usize].constant = Some(RealRational::from_parts(1.into(), 1.into()));
        cases.push((a, boolean, Rule::Boolean));
    }
    {
        let mut a = Arena::new();
        let from = a.add(K::Not, S::Boolean, &[1]);
        cases.push((a, from, Rule::Boolean));
    }
    for (a, from, rule) in cases {
        assert_step(a, from, 0, rule, false);
    }
}

fn mapped_fixture() -> (Originals, Rewritten) {
    let mut a = Arena::new();
    let p = a.variable(0, S::Boolean);
    let f = a.boolean(false);
    let from = a.add(K::Or, S::Boolean, &[p, f]);
    let step = a.step(from, p, Rule::Boolean);
    let (mut original, mut proposal) = fixture(a, vec![step]);
    original.nodes = proposal.arena.clone();
    original.roots[0].node = from;
    proposal.mapped = (0..original.nodes.len() as u32)
        .map(|id| Mapping {
            raw: id,
            result: id,
        })
        .collect();
    proposal.mapped[from as usize].result = p;
    proposal.originals.roots[0].node = p;
    (original, proposal)
}

#[test]
fn missing_or_wrong_rewrite_and_other_root_refuse() {
    let (original, proposal) = mapped_fixture();
    assert!(accepted(&original, proposal.clone()));
    let mut missing = proposal.clone();
    missing.steps.clear();
    assert!(!accepted(&original, missing));
    let mut wrong = proposal.clone();
    wrong.steps[0].to = 0;
    assert!(!accepted(&original, wrong));
    let mut other_root = proposal;
    other_root.originals.roots[0].node = 0;
    assert!(!accepted(&original, other_root));
}

#[test]
fn dependency_must_precede_its_consumer() {
    let mut a = Arena::new();
    let guard = a.variable(0, S::Boolean);
    let one = a.integer(1);
    let two = a.integer(2);
    let tree = a.add(K::Itte, S::Int, &[guard, one, two]);
    let from = a.equal(tree, one);
    let positive = a.equal(one, one);
    let negative = a.equal(two, one);
    let f = a.boolean(false);
    let to = a.add(K::Itte, S::Boolean, &[guard, 0, f]);
    let first = a.step(positive, 0, Rule::Equality);
    let second = a.step(negative, f, Rule::Equality);
    let last = a.step(from, to, Rule::TreeValue);
    let (original, mut proposal) = fixture(a, vec![first, second, last]);
    assert!(accepted(&original, proposal.clone()));
    proposal.steps.rotate_right(1);
    assert!(!accepted(&original, proposal));
}

#[test]
fn mismatched_sorts_and_swapped_symbols_refuse() {
    let mut a = Arena::new();
    let one = a.integer(1);
    assert_step(a, one, 0, Rule::Equality, false);
    let mut a = Arena::new();
    a.variable(0, S::Int);
    a.variable(1, S::Int);
    let (original, mut proposal) = fixture(a, Vec::new());
    proposal.originals.symbols.swap(0, 1);
    assert!(!accepted(&original, proposal));
}

#[test]
fn duplicate_structural_nodes_are_exact_aliases() {
    let mut a = Arena::new();
    let t = a.boolean(true);
    let from = a.add(K::Not, S::Boolean, &[t]);
    let f = a.boolean(false);
    assert_step(a, from, f, Rule::Boolean, true);
}

#[test]
fn empty_raw_junction_is_valid_but_empty_output_refuses() {
    let mut a = Arena::new();
    let empty = a.add(K::And, S::Boolean, &[]);
    let step = a.step(empty, 0, Rule::Boolean);
    let (original, mut proposal) = fixture(a, vec![step]);
    assert!(!accepted(&original, proposal.clone()));
    proposal.originals.nodes.truncate(1);
    proposal.output_sources.truncate(1);
    assert!(accepted(&original, proposal));
}

#[test]
fn stop_budget_and_bits_are_checked() {
    let (original, proposal) = mapped_fixture();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        check(&original, proposal.clone(), &control, &mut 0, 4096),
        Err(RewriteError::Incomplete)
    ));
    let mut a = Arena::new();
    a.integer(8);
    let (original, proposal) = fixture(a, Vec::new());
    assert!(matches!(
        check(&original, proposal, &control, &mut 1000, 1),
        Err(RewriteError::Incomplete)
    ));
}

#[test]
fn leaf_cache_respects_input_size_bound() {
    let (original, proposal) = tree_tree(false);
    let mut relation = Relation {
        view: &proposal,
        parents: Vec::new(),
        ranks: Vec::new(),
        lookup: HashMap::new(),
        leaf_cache: HashMap::new(),
        retained_leaves: 0,
        leaf_limit: original.nodes.len(),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let mut remaining = 1000;
    let mut meter = Meter {
        control: &control,
        remaining: &mut remaining,
        bits: 4096,
    };
    let tree = proposal
        .arena
        .iter()
        .position(|node| node.kind == K::Itte && node.sort == S::Int)
        .unwrap();
    let values = relation.leaves(tree as u32, &mut meter).unwrap();
    assert_eq!(values, vec![ExactInteger::from(1), ExactInteger::from(2)]);
    assert!(relation.retained_leaves <= original.nodes.len());
}

#[test]
fn boolean_ite_branch_identities_and_negations() {
    for positive_literal in [true, false] {
        for literal in [true, false] {
            for strengthen in [true, false] {
                let mut a = Arena::new();
                let c = a.variable(0, S::Boolean);
                let branch = a.variable(1, S::Boolean);
                let value = a.boolean(literal);
                let (p, n) = if positive_literal {
                    (value, branch)
                } else {
                    (branch, value)
                };
                let from = a.add(K::Itte, S::Boolean, &[c, p, n]);
                let negated = if (positive_literal && !literal) || (!positive_literal && literal) {
                    a.add(K::Not, S::Boolean, &[c])
                } else {
                    c
                };
                let kind = if literal { K::Or } else { K::And };
                let expected = a.add(kind, S::Boolean, &[negated, branch]);
                let to = if strengthen { 0 } else { expected };
                assert_step(a, from, to, Rule::Boolean, !strengthen);
            }
        }
    }
    for value in [true, false] {
        let mut a = Arena::new();
        let constant = a.boolean(value);
        let from = a.add(K::Not, S::Boolean, &[constant]);
        let to = a.boolean(!value);
        assert_step(a, from, to, Rule::Boolean, true);
    }
    for constant_guard in [true, false] {
        let mut a = Arena::new();
        let c = a.boolean(constant_guard);
        let one = a.integer(1);
        let two = a.integer(2);
        let from = a.add(K::Itte, S::Int, &[c, one, two]);
        assert_step(
            a,
            from,
            if constant_guard { one } else { two },
            Rule::Boolean,
            true,
        );
    }
    let mut a = Arena::new();
    let c = a.variable(0, S::Boolean);
    let one = a.integer(1);
    let from = a.add(K::Itte, S::Int, &[c, one, one]);
    assert_step(a, from, one, Rule::Boolean, true);
}

#[test]
fn signature_table_admits_existing_integer_boolean_shapes() {
    for (kind, sort, boolean_args, count) in [
        (K::UnaryMinus, S::Int, false, 1),
        (K::Add, S::Int, false, 1),
        (K::Sub, S::Int, false, 2),
        (K::Mul, S::Int, false, 2),
        (K::IntDiv, S::Int, false, 2),
        (K::IntMod, S::Int, false, 2),
        (K::IntAbs, S::Int, false, 1),
        (K::Not, S::Boolean, true, 1),
        (K::And, S::Boolean, true, 1),
        (K::Or, S::Boolean, true, 3),
        (K::Xor, S::Boolean, true, 2),
        (K::Implies, S::Boolean, true, 2),
        (K::Equal, S::Boolean, false, 2),
        (K::Equal, S::Boolean, true, 2),
        (K::Distinct, S::Boolean, false, 2),
        (K::Distinct, S::Boolean, true, 2),
        (K::LessThan, S::Boolean, false, 2),
        (K::LessEqual, S::Boolean, false, 2),
        (K::GreaterThan, S::Boolean, false, 2),
        (K::GreaterEqual, S::Boolean, false, 2),
    ] {
        for wrong_sort in [false, true] {
            let mut a = Arena::new();
            let arg = if boolean_args {
                a.boolean(false)
            } else {
                a.integer(1)
            };
            let sort = if wrong_sort {
                if sort == S::Int {
                    S::Boolean
                } else {
                    S::Int
                }
            } else {
                sort
            };
            a.add(kind, sort, &vec![arg; count]);
            let (original, proposal) = fixture(a, Vec::new());
            assert_eq!(accepted(&original, proposal), !wrong_sort, "{kind:?}");
        }
    }
}

#[test]
fn signature_and_symbol_corruption_refuse() {
    for kind in [
        K::Add,
        K::Not,
        K::Xor,
        K::Equal,
        K::IntDiv,
        K::Itte,
        K::RealNumeral,
    ] {
        let mut a = Arena::new();
        a.add(kind, S::Int, &[]);
        let (original, proposal) = fixture(a, Vec::new());
        assert!(!accepted(&original, proposal), "{kind:?}");
    }
    let mut a = Arena::new();
    a.variable(0, S::Int);
    let (original, proposal) = fixture(a, Vec::new());
    for change in 0..4 {
        let mut candidate = proposal.clone();
        match change {
            0 => candidate.originals.symbol_ids.insert(0, 1),
            1 => {
                candidate.originals.symbols[0].argument_sorts = vec![S::Int].into();
                None
            }
            2 => {
                candidate.arena[1].kind = K::Variable(1);
                None
            }
            _ => {
                candidate.arena[1].sort = S::Boolean;
                None
            }
        };
        assert!(!accepted(&original, candidate));
    }
}

#[test]
fn mapping_compaction_and_root_corruption_refuse() {
    let (original, proposal) = mapped_fixture();
    for change in 0..8 {
        let mut candidate = proposal.clone();
        match change {
            0 => {
                candidate.mapped.pop();
            }
            1 => {
                candidate.mapped[3].raw = 1;
            }
            2 => {
                candidate.mapped[3].result = 0;
            }
            3 => {
                candidate.output_sources.swap(1, 2);
            }
            4 => {
                candidate.originals.nodes[3].args = vec![2, 1].into();
            }
            5 => {
                candidate.originals.roots[0].position = 1;
            }
            6 => {
                candidate.originals.roots.pop();
            }
            _ => {
                candidate.originals.roots[0].node = u32::MAX;
            }
        }
        assert!(!accepted(&original, candidate), "change {change}");
    }
}

#[test]
fn nary_equality_cannot_drop_or_duplicate_a_child() {
    for duplicate in [false, true] {
        let mut a = Arena::new();
        let p = a.variable(0, S::Int);
        let q = a.variable(1, S::Int);
        let r = a.variable(2, S::Int);
        let from = a.add(K::Equal, S::Boolean, &[p, q, r]);
        let pq = a.equal(p, q);
        a.equal(p, r);
        let to = a.add(
            K::And,
            S::Boolean,
            &if duplicate { vec![pq, pq] } else { vec![pq] },
        );
        assert_step(a, from, to, Rule::NaryEquality, false);
    }
}

#[test]
fn tree_value_cannot_drop_a_branch_equality() {
    let mut a = Arena::new();
    let c = a.variable(0, S::Boolean);
    let one = a.integer(1);
    let two = a.integer(2);
    let tree = a.add(K::Itte, S::Int, &[c, one, two]);
    let from = a.equal(tree, one);
    let positive = a.equal(one, one);
    a.equal(two, one);
    let f = a.boolean(false);
    let to = a.add(K::Itte, S::Boolean, &[c, positive, f]);
    assert_step(a, from, to, Rule::TreeValue, false);
}

#[test]
fn prune_cannot_exclude_a_value_from_a_nonfinite_branch() {
    let mut a = Arena::new();
    let guard = a.variable(0, S::Boolean);
    let unknown = a.variable(1, S::Int);
    let one = a.integer(1);
    let two = a.integer(2);
    let tree = a.add(K::Itte, S::Int, &[guard, unknown, one]);
    let from = a.equal(tree, two);
    let to = a.boolean(false);
    assert_step(a, from, to, Rule::Prune, false);
}

#[test]
fn swapping_two_output_roots_preserves_positions_but_refuses_the_mapping() {
    let (mut original, mut proposal) = mapped_fixture();
    original.roots.push(RealRoot {
        node: 0,
        position: 1,
    });
    proposal.originals.roots.push(RealRoot {
        node: 0,
        position: 1,
    });
    assert!(accepted(&original, proposal.clone()));
    let first = proposal.originals.roots[0].node;
    let second = proposal.originals.roots[1].node;
    assert_ne!(first, second);
    proposal.originals.roots[0].node = second;
    proposal.originals.roots[1].node = first;
    assert_eq!(proposal.originals.roots.len(), original.roots.len());
    assert_eq!(proposal.originals.roots[0].position, 0);
    assert_eq!(proposal.originals.roots[1].position, 1);
    assert!(!accepted(&original, proposal));
}

#[test]
fn checker_cancellation_and_timeout_return_no_receipt() {
    use crate::query::CancellationToken;

    let (original, proposal) = mapped_fixture();
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        check(
            &original,
            proposal.clone(),
            &cancelled,
            &mut 1_000_000,
            4096
        ),
        Err(RewriteError::Stopped(StopReason::Cancelled))
    ));
    let expired = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        check(&original, proposal, &expired, &mut 1_000_000, 4096),
        Err(RewriteError::Stopped(StopReason::TimedOut))
    ));
}

fn shared_common_right_spine(repetitions: usize) -> (Originals, Rewritten) {
    let mut a = Arena::new();
    let guard = a.variable(0, S::Boolean);
    let mut layer: Vec<_> = (0..16).map(|value| a.integer(value)).collect();
    while layer.len() > 1 {
        layer = layer
            .chunks_exact(2)
            .map(|pair| a.add(K::Itte, S::Int, &[guard, pair[0], pair[1]]))
            .collect();
    }
    let common = layer[0];
    let source_nodes = a.0.len();
    let mut spine = common;
    for _ in 0..repetitions {
        spine = a.add(K::Itte, S::Int, &[guard, common, spine]);
    }
    let absent = a.integer(16);
    let from = a.equal(spine, absent);
    let to = a.boolean(false);
    let step = a.step(from, to, Rule::Prune);
    let (mut original, mut proposal) = fixture(a, vec![step]);
    original.nodes = proposal.arena[..source_nodes].to_vec();
    proposal.mapped = (0..source_nodes as u32)
        .map(|id| Mapping {
            raw: id,
            result: id,
        })
        .collect();
    (original, proposal)
}

#[test]
fn pending_leaf_values_refuse_a_shared_right_spine_without_stopping_the_parent() {
    let (original, proposal) = shared_common_right_spine(16);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        check(&original, proposal, &control, &mut 1_000_000, 4096),
        Err(RewriteError::Incomplete)
    ));
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn pending_leaf_values_below_the_bound_complete_the_same_prune() {
    let (original, proposal) = shared_common_right_spine(1);
    assert!(accepted(&original, proposal));
}

#[test]
fn tree_value_lifts_nonfinite_branches_without_strengthening_them() {
    for strengthened in [false, true] {
        let mut a = Arena::new();
        let guard = a.variable(0, S::Boolean);
        let x = a.variable(1, S::Int);
        let y = a.variable(2, S::Int);
        let one = a.integer(1);
        let tree = a.add(K::Itte, S::Int, &[guard, x, y]);
        let from = a.equal(tree, one);
        let positive = a.equal(x, one);
        let negative = a.equal(y, one);
        let f = a.boolean(false);
        let to = a.add(
            K::Itte,
            S::Boolean,
            &[guard, if strengthened { f } else { positive }, negative],
        );
        assert_step(a, from, to, Rule::TreeValue, !strengthened);
    }
}
