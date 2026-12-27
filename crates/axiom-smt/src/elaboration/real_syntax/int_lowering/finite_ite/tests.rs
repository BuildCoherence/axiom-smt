use super::*;
use crate::check_control::CheckControl;
use crate::query::{CancellationToken, CheckLimits};

fn prepared(body: &str) -> Originals {
    super::super::tests::prepare(body).originals
}

fn transformed(body: &str) -> (Originals, Rewritten) {
    let original = prepared(body);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let result = rewrite(&original, &mut meter)
        .unwrap()
        .expect("finite comparison");
    verify(&original, &result, &mut meter).unwrap();
    (original, result)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Value {
    Boolean(bool),
    Integer(rug::Integer),
}

fn evaluated(original: &Originals, assignment: usize) -> Vec<Value> {
    let mut values: Vec<Value> = Vec::new();
    let mut boolean_symbols = Vec::new();
    for (id, symbol) in original.symbols.iter().enumerate() {
        if symbol.result_sort == S::Boolean {
            boolean_symbols.push(id);
        }
    }
    for node in &original.nodes {
        let arg = |n: usize| values[index(node.args[n]).unwrap()].clone();
        let boolean = |n: usize| match arg(n) {
            Value::Boolean(value) => value,
            _ => panic!("Boolean operand"),
        };
        let integer = |n: usize| match arg(n) {
            Value::Integer(value) => value,
            _ => panic!("integer operand"),
        };
        let value = match node.kind {
            K::Variable(symbol) if node.sort == S::Boolean => {
                let bit = boolean_symbols
                    .iter()
                    .position(|&id| id == index(symbol).unwrap())
                    .unwrap();
                let bit = bit % usize::try_from(usize::BITS).unwrap();
                Value::Boolean(assignment & (1usize << bit) != 0)
            }
            K::Variable(_) => Value::Integer(rug::Integer::from(0)),
            K::IntNumeral => Value::Integer(node.constant.as_ref().unwrap().numerator().clone()),
            K::BoolLiteral(value) => Value::Boolean(value),
            K::Itte => {
                if boolean(0) {
                    arg(1)
                } else {
                    arg(2)
                }
            }
            K::Not => Value::Boolean(!boolean(0)),
            K::And => Value::Boolean((0..node.args.len()).all(boolean)),
            K::Or => Value::Boolean((0..node.args.len()).any(boolean)),
            K::Implies => Value::Boolean(!boolean(0) || boolean(1)),
            K::Xor => Value::Boolean((0..node.args.len()).filter(|&n| boolean(n)).count() % 2 != 0),
            K::Equal => Value::Boolean((1..node.args.len()).all(|n| arg(n) == arg(0))),
            K::UnaryMinus => Value::Integer(-integer(0)),
            K::Add | K::Sub | K::Mul => {
                let mut result = integer(0);
                for n in 1..node.args.len() {
                    let next = integer(n);
                    match node.kind {
                        K::Add => result += next,
                        K::Sub => result -= next,
                        K::Mul => result *= next,
                        _ => unreachable!(),
                    }
                }
                Value::Integer(result)
            }
            kind => panic!("unsupported synthetic evaluator node {kind:?}"),
        };
        values.push(value);
    }
    original
        .roots
        .iter()
        .map(|root| values[index(root.node).unwrap()].clone())
        .collect()
}

fn equivalent(body: &str) {
    let (original, rewritten) = transformed(body);
    let count = original
        .symbols
        .iter()
        .filter(|symbol| symbol.result_sort == S::Boolean)
        .count();
    for assignment in 0..(1usize << count) {
        assert_eq!(
            evaluated(&original, assignment),
            evaluated(&rewritten.originals, assignment)
        );
    }
}

#[test]
fn exact_constant_arithmetic_preserves_integer_value() {
    equivalent("(assert (= (ite b (+ 1 2) (- (* 4 2) 3)) (- 9 6)))");
    equivalent("(assert (= (ite b (- 123456789012345678901234567890) 2) (- 123456789012345678901234567890)))");
}

#[test]
fn exact_equality_orientation_and_nary_equality_preserve_all_operands() {
    equivalent("(assert (= 1 (ite b 1 2) (ite c 1 3)))");
    equivalent("(assert (not (= (ite b 1 2) 1)))");
}

#[test]
fn distinct_selectors_can_share_a_simplified_boolean_guard() {
    let body = "(assert (let ((p (ite b 1 2))) (= (ite (= p 1) 3 p) 2)))
                (assert (let ((q (ite b 4 5))) (= (ite (= q 4) 6 q) 5)))";
    equivalent(body);
    let (_, proof) = transformed(body);
    assert_eq!(
        proof
            .steps
            .iter()
            .filter(|step| matches!(step.rule, Rule::Bypass))
            .count(),
        2
    );
}

#[test]
fn repeated_selector_comparisons_preserve_all_arm_results() {
    for k in 0..=5 {
        equivalent(&format!(
            "(assert (let ((p (ite b 1 (ite c 2 3))))
            (= (ite (= 1 p) (ite c 4 p)
                    (ite (= p 2) (ite b p 3) (ite (= p 1) 5 p))) {k})))"
        ));
    }
    let (_, proof) = transformed("(assert (let ((p (ite b 1 2))) (= (ite (= p 1) 3 p) 2)))");
    assert!(proof.steps.iter().any(|s| matches!(s.rule, Rule::Bypass)));
}

#[test]
fn tree_value_booleanization_preserves_correlated_conditions() {
    equivalent("(assert (= (ite b (ite c 1 2) (ite b 2 3)) 2))");
}

#[test]
fn complete_leaf_pruning_handles_absent_singleton_and_repeated_values() {
    equivalent("(assert (= (ite b (- 2) (- 2)) (- 2)))(assert (= (ite c (- 2) 3) 9))");
}

#[test]
fn collapsed_singleton_alone_remains_an_eligible_comparison() {
    equivalent("(assert (= (ite b (- 2) (- 2)) (- 2)))");
    equivalent("(assert (not (= (ite b 7 7) 8)))");
}

#[test]
fn constant_guard_can_remove_a_nonfinite_branch() {
    equivalent("(assert (= (ite true 1 x) 1))");
    equivalent("(assert (= (ite false x (- 2)) (- 2)))");
}

#[test]
fn equality_orientation_is_checked_before_constant_evaluation() {
    equivalent("(assert (= (ite false 1 2) 1))");
}

#[test]
fn finite_tree_tree_intersection_handles_empty_and_correlated_sets() {
    equivalent("(assert (= (ite b 1 2) (ite c 2 3)))(assert (not (= (ite b 1 2) (ite c 4 5))))");
    equivalent("(assert (= (ite b (ite c 1 2) 3) (ite c 1 (ite b 2 4))))");
}

#[test]
fn boolean_ite_identities_preserve_all_truth_assignments() {
    for branches in [
        "true false",
        "false true",
        "c false",
        "false c",
        "true c",
        "c true",
        "c c",
    ] {
        equivalent(&format!(
            "(assert (and (= (ite b 1 2) 1) (ite b {branches})))"
        ));
    }
}

#[test]
fn boolean_junction_sharing_and_complements_preserve_truth() {
    equivalent("(assert (and (= (ite b 1 2) 1) (and c true c) (not (not d))))");
    equivalent("(assert (or (= (ite b 1 2) 1) c (not c) false))");
}

#[test]
fn nested_shared_junctions_preserve_dag_size_and_linear_work() {
    fn measured(depth: usize, kind: K) -> (usize, usize) {
        let mut original = prepared("(assert (= (ite b 1 2) 1))");
        let mut previous = original.roots[0].node;
        let mut source_symbol = original.symbol_ids.keys().copied().max().unwrap() + 1;
        for level in 0..depth {
            let symbol = u32::try_from(original.symbols.len()).unwrap();
            original
                .symbols
                .push(crate::certify::real_eval::RealSymbol {
                    name: format!("sharing_{level}"),
                    result_sort: S::Boolean,
                    argument_sorts: Box::new([]),
                });
            original.symbol_ids.insert(source_symbol, symbol);
            source_symbol += 1;
            let variable = u32::try_from(original.nodes.len()).unwrap();
            original.nodes.push(RealNode {
                kind: K::Variable(symbol),
                sort: S::Boolean,
                args: Box::new([]),
                constant: None,
            });
            let conjunction = u32::try_from(original.nodes.len()).unwrap();
            original.nodes.push(RealNode {
                kind,
                sort: S::Boolean,
                args: Box::new([previous, previous, variable]),
                constant: None,
            });
            previous = conjunction;
        }
        original.roots[0].node = previous;
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: 1_048_576,
        };
        let rewritten = rewrite(&original, &mut meter).unwrap().unwrap();
        verify(&original, &rewritten, &mut meter).unwrap();
        for assignment in [0, usize::MAX, usize::MAX / 3, usize::MAX / 5] {
            assert_eq!(
                evaluated(&original, assignment),
                evaluated(&rewritten.originals, assignment)
            );
        }
        assert_eq!(
            rewritten
                .originals
                .nodes
                .iter()
                .filter(|node| node.kind == kind)
                .count(),
            depth
        );
        assert!(rewritten
            .originals
            .nodes
            .iter()
            .filter(|node| node.kind == kind)
            .all(|node| node.args.len() == 2));
        (original.nodes.len(), meter.used)
    }

    for kind in [K::And, K::Or] {
        let (small_nodes, small_work) = measured(32, kind);
        let (large_nodes, large_work) = measured(64, kind);
        assert!(large_nodes < small_nodes * 2);
        assert!(large_work < small_work * 3);
    }
}

#[test]
fn finite_leaf_sets_distinguish_definition_arguments() {
    equivalent("(define-fun f ((p Int)) Int (ite b p 2))(assert (= (f 1) 1))(assert (= (f 3) 3))");
}

#[test]
fn qualified_integer_ite_guard_preserves_producer_terms() {
    equivalent("(assert (= (ite (as b Bool) 1 2) 1))");
}

#[test]
fn unknown_leaf_set_never_proves_absence() {
    equivalent("(assert (= (ite b 1 2) 1))(assert (= (ite c x 2) 3))");
}

#[test]
fn no_finite_comparison_returns_no_rewritten_view() {
    for body in [
        "(assert (= (+ x (ite b 1 2)) 4))",
        "(assert (= (ite b x 2) 3))",
        "(assert (< (ite b 1 2) 3))",
        "(assert (= x (+ 1 2)))",
    ] {
        let original = prepared(body);
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: 1_048_576,
        };
        assert!(rewrite(&original, &mut meter).unwrap().is_none());
    }
}

#[test]
fn replacements_hold_in_negative_and_mixed_boolean_contexts() {
    equivalent("(assert (=> (= (ite b 1 2) 1) (not (= (ite c 2 3) 3))))");
    equivalent("(assert (xor (= (ite b 1 2) 1) (= (ite c 2 3) 3)))");
    equivalent("(assert (= (= (ite b 1 2) 1) (not (= (ite c 2 3) 2))))");
    equivalent("(assert (and (= (ite b 1 2) 1) (ite (not b) false c)))");
}

#[test]
fn unrelated_arithmetic_is_retained_beside_a_finite_comparison() {
    equivalent("(assert (= (ite b 1 2) 1))(assert (= (+ x (ite c x 2)) (- y 3)))");
}

#[test]
fn witness_rejects_altered_constant() {
    let (original, mut result) = transformed("(assert (= (ite b 1 2) 1))");
    let numeral = result
        .arena
        .iter_mut()
        .find(|record| record.kind == K::IntNumeral)
        .unwrap();
    numeral.constant = Some(RealRational::from_parts(
        rug::Integer::from(99),
        rug::Integer::from(1),
    ));
    rejected(&original, &result);
}

#[test]
fn witness_rejects_altered_branch() {
    let (original, mut result) = transformed("(assert (= (ite b 1 2) 1))");
    let tree = result
        .arena
        .iter_mut()
        .find(|record| record.kind == K::Itte && record.sort == S::Int)
        .unwrap();
    tree.args.swap(1, 2);
    rejected(&original, &result);
}

#[test]
fn witness_rejects_missing_premises_and_changed_root_position() {
    let (original, mut result) = transformed("(assert (= (ite b 1 2) 1))");
    result.steps.clear();
    rejected(&original, &result);
    let (original, mut result) = transformed("(assert (= (ite b 1 2) 1))");
    result.originals.roots[0].position += 1;
    rejected(&original, &result);
}

#[test]
fn witness_rejects_malformed_finite_tree() {
    let (original, mut result) = transformed("(assert (= (ite b 1 2) 1))");
    let tree = result
        .arena
        .iter_mut()
        .find(|record| record.kind == K::Itte && record.sort == S::Int)
        .unwrap();
    tree.args[1] = tree.args[0];
    rejected(&original, &result);
}

#[test]
fn cancelled_rewrite_and_exhausted_work_return_no_partial_view() {
    let original = prepared("(assert (= (ite b 1 2) 1))");
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    assert!(matches!(
        rewrite(&original, &mut meter),
        Err(Failure::Stopped(StopReason::Cancelled))
    ));
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: 1,
        bits: 1_048_576,
    };
    assert!(matches!(
        rewrite(&original, &mut meter),
        Err(Failure::Incomplete { .. })
    ));
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let fresh = rewrite(&original, &mut meter).unwrap().unwrap();
    verify(&original, &fresh, &mut meter).unwrap();
}

fn rejected(original: &Originals, result: &Rewritten) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    assert!(verify(original, result, &mut meter).is_err());
}

#[test]
fn malformed_source_operand_and_nested_negation_are_refused() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut original = prepared("(assert (= (ite b 1 2) 1))");
    original.nodes.push(RealNode {
        kind: K::Not,
        sort: S::Boolean,
        args: vec![u32::MAX].into_boxed_slice(),
        constant: None,
    });
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    assert!(matches!(
        rewrite(&original, &mut meter),
        Err(Failure::Defect(_))
    ));

    let mut original = prepared("(assert (= (ite b 1 2) 1))");
    let malformed = u32::try_from(original.nodes.len()).unwrap();
    original.nodes.push(RealNode {
        kind: K::Not,
        sort: S::Boolean,
        args: Box::new([]),
        constant: None,
    });
    original.nodes.push(RealNode {
        kind: K::Not,
        sort: S::Boolean,
        args: vec![malformed].into_boxed_slice(),
        constant: None,
    });
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    assert!(matches!(
        rewrite(&original, &mut meter),
        Err(Failure::Defect(_))
    ));
}

#[test]
fn malformed_witness_indices_arities_and_compaction_are_refused() {
    type Mutation = fn(&mut Rewritten);
    let mutations: &[(&str, Mutation)] = &[
        ("arena child", |result| {
            let record = result
                .arena
                .iter_mut()
                .find(|record| record.kind == K::Itte && record.sort == S::Int)
                .unwrap();
            record.args[1] = u32::MAX;
        }),
        ("step source", |result| result.steps[0].from = u32::MAX),
        ("step target", |result| result.steps[0].to = u32::MAX),
        ("short conditional", |result| {
            let record = result
                .arena
                .iter_mut()
                .find(|record| record.kind == K::Itte && record.sort == S::Int)
                .unwrap();
            record.args = vec![record.args[0]].into_boxed_slice();
        }),
        ("short conjunction", |result| {
            let conjunction = result
                .steps
                .iter()
                .find_map(|step| match &step.rule {
                    Rule::TreeTree { conjunctions } => conjunctions.first().copied(),
                    _ => None,
                })
                .unwrap();
            result.arena[index(conjunction).unwrap()].args = Box::new([]);
        }),
        ("missing mapping", |result| {
            result.mapped.pop();
        }),
        ("output order", |result| result.output_sources.swap(0, 1)),
        ("output range", |result| result.output_sources[0] = u32::MAX),
        ("mapped result", |result| {
            result.mapped.last_mut().unwrap().result = u32::MAX;
        }),
    ];
    for &(name, mutate) in mutations {
        let (original, mut result) = transformed("(assert (= (ite b 1 2) (ite c 1 3)))");
        mutate(&mut result);
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: 1_048_576,
        };
        assert!(verify(&original, &result, &mut meter).is_err(), "{name}");
    }
}

#[test]
fn retained_leaf_values_are_bounded_by_source_nodes_and_edges() {
    let mut tree = "0".to_owned();
    for value in 1..65 {
        tree = format!("(ite b {value} {tree})");
    }
    let original = prepared(&format!("(assert (= {tree} 0))"));
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let rewritten = rewrite(&original, &mut meter).unwrap().unwrap();
    verify(&original, &rewritten, &mut meter).unwrap();
    for assignment in [0, 1] {
        assert_eq!(
            evaluated(&original, assignment),
            evaluated(&rewritten.originals, assignment)
        );
    }
    assert!(control.poll().is_ok());
}

fn leaf_builder(limit: usize) -> Builder {
    Builder {
        cases: Cases::default(),
        arena: Vec::new(),
        leaves: Vec::new(),
        leaf_values: 0,
        leaf_limit: limit,
        cached_leaves: VecDeque::new(),
        keys: HashMap::new(),
        next: Vec::new(),
        pairs: HashMap::new(),
        steps: Vec::new(),
        changed: false,
    }
}

#[test]
fn colliding_interned_nodes_keep_distinct_identities_and_reuse_equal_nodes() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut builder = leaf_builder(0);
    let no = builder.boolean(false, &mut meter).unwrap();
    let yes = builder.boolean(true, &mut meter).unwrap();
    let variable = RealNode {
        kind: K::Variable(0),
        sort: S::Boolean,
        args: Box::new([]),
        constant: None,
    };
    builder.keys.insert(key(&variable), yes);
    builder.next[index(yes).unwrap()] = no;
    let id = builder.intern(variable.clone(), &mut meter).unwrap();
    assert_ne!(id, no);
    assert_ne!(id, yes);
    assert_eq!(builder.intern(variable, &mut meter).unwrap(), id);
    let hash = key(builder.node(no).unwrap());
    builder.keys.insert(hash, id);
    assert_eq!(builder.boolean(false, &mut meter).unwrap(), no);
    assert_eq!(builder.boolean(true, &mut meter).unwrap(), yes);
}

#[test]
fn tree_value_pairs_expand_locally_without_leaf_sets() {
    fn measured(depth: usize) -> usize {
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: 4096,
        };
        let mut builder = leaf_builder(1);
        let guard = builder
            .raw(K::Variable(0), S::Boolean, Vec::new(), &mut meter)
            .unwrap();
        let mut tree = builder.integer(ExactInteger::from(0), &mut meter).unwrap();
        for value in 1..=depth {
            let value = builder
                .integer(
                    ExactInteger::from(i64::try_from(value).unwrap()),
                    &mut meter,
                )
                .unwrap();
            tree = builder
                .raw(K::Itte, S::Int, vec![guard, value, tree], &mut meter)
                .unwrap();
        }
        let start = meter.used;
        for value in 0..=depth + 1 {
            let value = builder
                .integer(
                    ExactInteger::from(i64::try_from(value).unwrap()),
                    &mut meter,
                )
                .unwrap();
            let result = builder.equality(tree, value, &mut meter).unwrap();
            assert_eq!(builder.node(result).unwrap().sort, S::Boolean);
        }
        assert_eq!(builder.leaf_values, 0);
        assert!(builder.cached_leaves.is_empty());
        assert!(builder
            .steps
            .iter()
            .all(|step| !matches!(step.rule, Rule::Prune)));
        meter.used - start
    }
    let small = measured(32);
    let large = measured(64);
    assert!(large < small * 5);
}

#[test]
fn branching_tree_value_proofs_keep_the_boolean_normal_forms() {
    for (body, expected) in [
        ("(assert (= (ite b 1 2) 9))", K::BoolLiteral(false)),
        ("(assert (= (ite b 9 9) 9))", K::BoolLiteral(true)),
    ] {
        let (_, result) = transformed(body);
        assert_eq!(
            result.originals.nodes[index(result.originals.roots[0].node).unwrap()].kind,
            expected
        );
        assert!(result
            .steps
            .iter()
            .all(|step| !matches!(step.rule, Rule::Prune)));
    }
    let (_, result) = transformed("(assert (= (ite b 1 2) 1))");
    assert!(matches!(
        result.originals.nodes[index(result.originals.roots[0].node).unwrap()].kind,
        K::Variable(_)
    ));
    assert!(result
        .steps
        .iter()
        .any(|step| matches!(step.rule, Rule::TreeValue)));
    let (_, result) = transformed("(assert (= (ite b 1 2) 2))");
    assert_eq!(
        result.originals.nodes[index(result.originals.roots[0].node).unwrap()].kind,
        K::Not
    );
}

#[test]
fn tree_tree_proofs_still_cover_the_exact_intersection() {
    let (_, result) = transformed("(assert (= (ite b 1 2) (ite c 2 3)))");
    assert!(result.steps.iter().any(|step| matches!(&step.rule,
        Rule::TreeTree { conjunctions } if conjunctions.len() == 1)));
    equivalent("(assert (= (ite b 1 2) (ite c 2 3)))");
}

#[test]
fn tree_value_expansion_keeps_nonfinite_pairs_unchanged() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut builder = leaf_builder(1);
    let early = builder
        .raw(K::Variable(0), S::Int, Vec::new(), &mut meter)
        .unwrap();
    let one = builder.integer(ExactInteger::from(1), &mut meter).unwrap();
    let later = builder
        .raw(K::Variable(1), S::Int, Vec::new(), &mut meter)
        .unwrap();
    for unknown in [early, later] {
        let raw = builder.eq_raw(unknown, one, &mut meter).unwrap();
        assert_eq!(builder.equality(unknown, one, &mut meter).unwrap(), raw);
        assert_eq!(builder.equality(one, unknown, &mut meter).unwrap(), raw);
    }
    assert!(builder.steps.is_empty());
    assert!(builder.cached_leaves.is_empty());
}

#[test]
fn optional_leaf_cache_eviction_preserves_finite_status_and_exact_sets() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut builder = leaf_builder(2);
    let guard = builder
        .raw(K::Variable(0), S::Boolean, Vec::new(), &mut meter)
        .unwrap();
    let one = builder.integer(ExactInteger::from(1), &mut meter).unwrap();
    let two = builder.integer(ExactInteger::from(2), &mut meter).unwrap();
    let three = builder.integer(ExactInteger::from(3), &mut meter).unwrap();
    let first = builder
        .raw(K::Itte, S::Int, vec![guard, two, one], &mut meter)
        .unwrap();
    let second = builder
        .raw(K::Itte, S::Int, vec![guard, three, two], &mut meter)
        .unwrap();
    assert_eq!(builder.leaf_values, 0);
    let first_values = builder.complete(first, &mut meter).unwrap().unwrap();
    assert_eq!(
        first_values.as_ref(),
        &[ExactInteger::from(1), ExactInteger::from(2)]
    );
    assert_eq!(builder.leaf_values, 2);
    let second_values = builder.complete(second, &mut meter).unwrap().unwrap();
    assert_eq!(
        second_values.as_ref(),
        &[ExactInteger::from(2), ExactInteger::from(3)]
    );
    assert!(matches!(
        builder.leaves[first as usize],
        Leaves::Finite(None)
    ));
    assert!(builder.finite(first).unwrap());
    let repeated = builder.complete(first, &mut meter).unwrap().unwrap();
    assert_eq!(repeated.as_ref(), first_values.as_ref());
    let cached = builder.complete(first, &mut meter).unwrap().unwrap();
    assert!(Rc::ptr_eq(&repeated, &cached));
    assert!(builder.leaf_values <= builder.leaf_limit);
    assert!(builder.cached_leaves.len() <= builder.leaf_values);
    assert!(control.poll().is_ok());
}

#[test]
fn a_leaf_set_larger_than_the_cache_budget_is_still_complete() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut builder = leaf_builder(1);
    let guard = builder
        .raw(K::Variable(0), S::Boolean, Vec::new(), &mut meter)
        .unwrap();
    let one = builder.integer(ExactInteger::from(1), &mut meter).unwrap();
    let two = builder.integer(ExactInteger::from(2), &mut meter).unwrap();
    let tree = builder
        .raw(K::Itte, S::Int, vec![guard, two, one], &mut meter)
        .unwrap();
    let unknown = builder
        .raw(K::Variable(1), S::Int, Vec::new(), &mut meter)
        .unwrap();
    let nonfinite = builder
        .raw(K::Itte, S::Int, vec![guard, unknown, one], &mut meter)
        .unwrap();
    for _ in 0..2 {
        let values = builder.complete(tree, &mut meter).unwrap().unwrap();
        assert_eq!(
            values.as_ref(),
            &[ExactInteger::from(1), ExactInteger::from(2)]
        );
        assert_eq!(builder.leaf_values, 0);
        assert!(builder.cached_leaves.is_empty());
        assert!(builder.finite(tree).unwrap());
    }
    assert!(!builder.finite(nonfinite).unwrap());
    assert!(builder.complete(nonfinite, &mut meter).unwrap().is_none());
}

#[test]
fn shared_leaf_subtrees_are_visited_once_per_uncached_query() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut builder = leaf_builder(2);
    let guard = builder
        .raw(K::Variable(0), S::Boolean, Vec::new(), &mut meter)
        .unwrap();
    let mut layer: Vec<_> = (0..32)
        .map(|value| {
            builder
                .integer(ExactInteger::from(value), &mut meter)
                .unwrap()
        })
        .collect();
    while layer.len() > 1 {
        layer = layer
            .chunks_exact(2)
            .map(|pair| {
                builder
                    .raw(K::Itte, S::Int, vec![guard, pair[0], pair[1]], &mut meter)
                    .unwrap()
            })
            .collect();
    }
    let common = layer[0];
    let mut root = common;
    for _ in 0..64 {
        root = builder
            .raw(K::Itte, S::Int, vec![guard, common, root], &mut meter)
            .unwrap();
    }
    assert_eq!(builder.leaf_values, 0);
    let start = meter.used;
    let values = builder.complete(root, &mut meter).unwrap().unwrap();
    let expected: Vec<_> = (0..32).map(ExactInteger::from).collect();
    assert_eq!(values.as_ref(), expected.as_slice());
    assert!(meter.used - start <= builder.arena.len() * 8 + expected.len() * 5 * 3);
    assert_eq!(builder.leaf_values, 0);
    assert!(builder.cached_leaves.is_empty());
    assert!(control.poll().is_ok());
}

#[test]
fn leaf_sorting_preserves_order_and_uniqueness() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    for input in [vec![], vec![1], vec![4, -1, 3, -1, 0]] {
        let mut values: Vec<_> = input.iter().copied().map(ExactInteger::from).collect();
        let mut expected = values.clone();
        expected.sort();
        expected.dedup();
        sort_leaves(&mut values, &mut meter).unwrap();
        assert_eq!(values, expected);
    }
}
