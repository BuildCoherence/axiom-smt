use super::*;
use crate::engine::bv_preprocess::passes::*;
use crate::engine::bv_preprocess::{SubstitutionStep, Walk};
use crate::engine::hash::FxHashSet;

#[test]
fn flatten_preserves_left_to_right_root_order() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let three = fx.const_(3);
    let a = fx.equal(x, one);
    let b = fx.equal(x, two);
    let c = fx.equal(x, three);
    let ab = fx.and(a, b);
    let original = fx.finish(&[ab, c]);
    let ctl = control();
    let roots = flatten_roots(&original, &mut Walk::new(&ctl)).unwrap();
    assert_eq!(roots.iter().map(|r| r.node).collect::<Vec<_>>(), [a, b, c]);
    assert_eq!(
        roots.iter().map(|r| r.ordinal).collect::<Vec<_>>(),
        [0, 1, 2]
    );
}

#[test]
fn flatten_keeps_disjunction_as_one_root() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let a = fx.equal(x, one);
    let b = fx.equal(x, two);
    let disjunction = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[a, b])
        .unwrap();
    let original = fx.finish(&[disjunction]);
    let ctl = control();
    let roots = flatten_roots(&original, &mut Walk::new(&ctl)).unwrap();
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].node, disjunction);
}

#[test]
fn occurs_refuses_definition_at_selection_before_ir_rewrite() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let rhs = fx.add(x, one);
    let eq = fx.equal(x, rhs);
    let original = fx.finish(&[eq]);
    let ctl = control();
    let definitions = find_definitions(&original, original.roots(), &mut Walk::new(&ctl)).unwrap();
    assert!(
        definitions.is_empty(),
        "P2 selection must exclude the self-definition"
    );
}

#[test]
fn cycle_refuses_second_definition_before_ir_rewrite() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let xy = fx.equal(x, y);
    let yx = fx.equal(y, x);
    let original = fx.finish(&[xy, yx]);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(original.nodes(), &mut walk).unwrap();
    let definitions = find_definitions(&original, original.roots(), &mut walk).unwrap();
    assert_eq!(definitions.len(), 2);
    let (redirect, dropped, steps) =
        build_substitution(&definitions, original.nodes(), &pos, &mut walk).unwrap();
    assert_eq!(redirect.len(), 1);
    assert_eq!(redirect.get(&x), Some(&y));
    assert!(!redirect.contains_key(&y));
    assert_eq!(dropped, FxHashSet::from_iter([0]));
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0].variable, x);
}

fn one_definition() -> (BvProblem, IrId, IrId) {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let four = fx.const_(4);
    let eq = fx.equal(x, four);
    (fx.finish(&[eq]), x, four)
}

fn selected(problem: &BvProblem) -> Selected {
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let definitions = find_definitions(problem, problem.roots(), &mut walk).unwrap();
    build_substitution(&definitions, problem.nodes(), &pos, &mut walk).unwrap()
}

#[test]
fn substitution_redirects_to_the_asserted_rhs() {
    let (problem, x, four) = one_definition();
    let (redirect, _, _) = selected(&problem);
    assert_eq!(redirect.get(&x), Some(&four));
}

#[test]
fn substitution_drops_exactly_the_accepted_definition_root() {
    let (problem, _, _) = one_definition();
    let (_, dropped, _) = selected(&problem);
    assert_eq!(dropped, FxHashSet::from_iter([0]));
    let (redirect, _, _) = selected(&problem);
    let (rewritten, _) = problem.substitute(&redirect, &dropped, &control()).unwrap();
    assert!(rewritten.roots().is_empty());
}

#[test]
fn substitution_records_the_variable_rhs_and_polarity() {
    let (problem, x, four) = one_definition();
    let (_, _, steps) = selected(&problem);
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0].variable, x);
    assert_eq!(steps[0].right_hand_side, four);
    assert_eq!(steps[0].constant, None);
}

#[test]
fn first_definition_wins_and_conflicting_root_remains_asserted() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let four = fx.const_(4);
    let five = fx.const_(5);
    let first = fx.equal(x, four);
    let second = fx.equal(x, five);
    let original = fx.finish(&[first, second]);
    let (redirect, dropped, steps) = selected(&original);
    assert_eq!(redirect.get(&x), Some(&four));
    assert_eq!(dropped, FxHashSet::from_iter([0]));
    assert_eq!(steps.len(), 1);
    let (rewritten, _) = original
        .substitute(&redirect, &dropped, &control())
        .unwrap();
    assert_eq!(rewritten.roots().len(), 1);
    assert!(!sat(&rewritten));
}

fn embedded_problem(negative: bool) -> (BvProblem, IrId) {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let truth = fx.bconst(true);
    let other = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[atom, truth])
        .unwrap();
    let asserted = if negative { fx.not(atom) } else { atom };
    (fx.finish(&[asserted, other]), atom)
}

#[test]
fn embedded_negated_atom_records_false() {
    let (problem, atom) = embedded_problem(true);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert_eq!(polarity.get(&atom), Some(&false));
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0].constant, Some(false));
    let (rewritten, _) = apply_embedded(&problem, &polarity, &mut walk, &ctl).unwrap();
    assert!(sat(&rewritten));
}

#[test]
fn embedded_duplicate_root_occurrences_remain_distinct_premises() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let problem = fx.finish(&[atom, atom]);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert_eq!(polarity, FxHashMap::from_iter([(atom, true)]));
    assert_eq!(steps.len(), 2);
    assert!(steps.iter().all(|step| {
        step.variable == atom && step.right_hand_side == atom && step.constant == Some(true)
    }));
}

#[test]
fn embedded_lone_negative_premise_is_not_shared_with_itself() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let negative = fx.not(atom);
    let problem = fx.finish(&[negative]);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert!(polarity.is_empty());
    assert!(steps.is_empty());
}

#[test]
fn embedded_sharing_reaches_nested_dags_but_ignores_unreachable_parents() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let shared = fx.ult(x, y);
    let unshared = fx.equal(x, y);
    let truth = fx.bconst(true);
    let mut nested = shared;
    for _ in 0..32 {
        nested = fx.and(nested, nested);
    }
    let unreachable = fx.and(unshared, truth);
    let full = fx.finish(&[shared, unshared, nested, unreachable]);
    let problem = full
        .with_roots(full.roots()[..3].to_vec(), &control())
        .unwrap();
    assert_eq!(problem.nodes().len(), full.nodes().len());
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert_eq!(polarity, FxHashMap::from_iter([(shared, true)]));
    assert_eq!(steps.len(), 1);
    assert_eq!(steps[0].variable, shared);
}

#[test]
fn embedded_no_op_discovery_visits_shared_terms_linearly() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let mut term = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let mut roots = Vec::new();
    for _ in 0..192 {
        term = fx.add(term, one);
        roots.push(fx.equal(term, y));
    }
    let problem = fx.finish(&roots);
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let mut walk = Walk::new(&ctl);
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert!(polarity.is_empty());
    assert!(steps.is_empty());
    let edges: usize = problem
        .nodes()
        .iter()
        .map(|node| node.arguments.len())
        .sum();
    assert!(walk.visits <= problem.nodes().len() + edges + 2 * problem.roots().len());
}

fn find_embedded_reference(
    problem: &BvProblem,
    pos: &FxHashMap<IrId, usize>,
    walk: &mut Walk<'_>,
) -> Result<(FxHashMap<IrId, bool>, Vec<SubstitutionStep>), FoldFailure> {
    use crate::engine::ir::IrKind;

    let nodes = problem.nodes();
    let is_atom = |position: usize| {
        let node = &nodes[position];
        node.width.is_none()
            && matches!(
                node.kind,
                IrKind::Ground(Operator::Apply(_) | Operator::Equal)
                    | IrKind::BitVector(crate::engine::ir::BvKind::Compare(_))
            )
    };
    let mut polarity = FxHashMap::default();
    let mut steps = Vec::new();
    for root in problem.roots() {
        let node = &nodes[pos[&root.node]];
        let (atom, positive) = if node.kind == IrKind::Ground(Operator::Not) {
            let inner = node.arguments[0];
            if !is_atom(pos[&inner]) {
                continue;
            }
            (inner, false)
        } else if is_atom(pos[&root.node]) {
            (node.id, true)
        } else {
            continue;
        };
        let mut shared = false;
        for other in problem.roots() {
            if other.ordinal != root.ordinal && occurs(atom, other.node, nodes, pos, walk)? {
                shared = true;
                break;
            }
        }
        if !shared {
            continue;
        }
        if polarity
            .get(&atom)
            .is_some_and(|existing| *existing != positive)
        {
            #[cfg(not(feature = "certify"))]
            return Err(FoldFailure::Unsat);
            #[cfg(feature = "certify")]
            break;
        }
        polarity.insert(atom, positive);
        steps.push(SubstitutionStep {
            variable: atom,
            right_hand_side: root.node,
            constant: Some(positive),
        });
    }
    Ok((polarity, steps))
}

#[test]
fn embedded_discovery_matches_per_root_search_for_all_root_subsets_and_orders() {
    use crate::engine::ir::BvRootOccurrence;

    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let first = fx.ult(x, y);
    let second = fx.equal(x, y);
    let negative_first = fx.not(first);
    let negative_second = fx.not(second);
    let repeated = fx.and(first, first);
    let nested = fx.and(repeated, second);
    let roots = [
        first,
        negative_first,
        second,
        negative_second,
        nested,
        first,
    ];
    let full = fx.finish(&roots);
    let ctl = control();
    let pos = positions(full.nodes(), &mut Walk::new(&ctl)).unwrap();
    for subset in 0..1usize << roots.len() {
        for reverse in [false, true] {
            let mut selected = roots
                .iter()
                .enumerate()
                .filter_map(|(index, &node)| (subset & (1 << index) != 0).then_some(node))
                .collect::<Vec<_>>();
            if reverse {
                selected.reverse();
            }
            let problem = full
                .with_roots(
                    selected
                        .iter()
                        .enumerate()
                        .map(|(index, &node)| BvRootOccurrence {
                            ordinal: u32::try_from(index).unwrap(),
                            node,
                        })
                        .collect(),
                    &ctl,
                )
                .unwrap();
            let actual = find_embedded(&problem, &pos, &mut Walk::new(&ctl));
            let expected = find_embedded_reference(&problem, &pos, &mut Walk::new(&ctl));
            match (actual, expected) {
                (Ok((actual_polarity, actual_steps)), Ok((expected_polarity, expected_steps))) => {
                    assert_eq!(actual_polarity, expected_polarity);
                    let signature = |steps: Vec<SubstitutionStep>| {
                        steps
                            .into_iter()
                            .map(|step| (step.variable, step.right_hand_side, step.constant))
                            .collect::<Vec<_>>()
                    };
                    assert_eq!(signature(actual_steps), signature(expected_steps));
                }
                (Err(actual), Err(expected)) => assert_eq!(actual, expected),
                results => panic!("embedded discovery mismatch: {results:?}"),
            }
        }
    }
}

#[test]
#[cfg(not(feature = "certify"))]
fn embedded_opposite_assertions_are_a_pass_level_contradiction() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let negated = fx.not(atom);
    let problem = fx.finish(&[atom, negated]);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    assert!(matches!(
        find_embedded(&problem, &pos, &mut walk),
        Err(FoldFailure::Unsat)
    ));
}

#[test]
fn fold_removes_only_true_roots() {
    let mut fx = Fx::new(&[("x", W)]);
    let truth = fx.bconst(true);
    let x = fx.var("x");
    let one = fx.const_(1);
    let eq = fx.equal(x, one);
    let problem = fx.finish(&[truth, eq, truth]);
    let ctl = control();
    let folded = fold_boolean_roots(&problem, &mut Walk::new(&ctl)).unwrap();
    assert_eq!(folded.len(), 1);
    assert_eq!(folded[0].node, eq);
    assert_eq!(folded[0].ordinal, 0);
}

#[test]
#[cfg(not(feature = "certify"))]
fn fold_false_root_returns_a_pass_level_contradiction() {
    let mut fx = Fx::new(&[("x", W)]);
    let falsehood = fx.bconst(false);
    let problem = fx.finish(&[falsehood]);
    let ctl = control();
    assert!(matches!(
        fold_boolean_roots(&problem, &mut Walk::new(&ctl)),
        Err(FoldFailure::Unsat)
    ));
}

#[test]
fn reconstruction_restores_the_substituted_variable_value_before_guard() {
    let (original, x, _) = one_definition();
    let (redirect, dropped, _) = selected(&original);
    let (transformed, value_source) = original
        .substitute(&redirect, &dropped, &control())
        .unwrap();
    let candidate = match decide_bv(&transformed, &budget(), &control()).unwrap() {
        BvOutcome::Satisfiable(candidate) => candidate,
        _ => panic!("satisfiable definition"),
    };
    let record = SubstitutionRecord {
        steps: Vec::new(),
        value_source,
        #[cfg(feature = "certify")]
        roots: Vec::new(),
        #[cfg(feature = "certify")]
        rewrites: None,
    };
    let restored = reconstruct(&original, &transformed, &candidate, &record, &control()).unwrap();
    let variable = restored.nodes.iter().find(|node| node.source == x).unwrap();
    assert_eq!(variable.bits, bits_of(4));
}

#[test]
fn guard_rejects_wrong_variable_value_without_fallback() {
    let (original, x, _) = one_definition();
    let mut candidate = match decide_bv(&original, &budget(), &control()).unwrap() {
        BvOutcome::Satisfiable(candidate) => candidate,
        _ => panic!("satisfiable definition"),
    };
    candidate
        .nodes
        .iter_mut()
        .find(|node| node.source == x)
        .unwrap()
        .bits = bits_of(5);
    assert!(matches!(
        guard(&original, &candidate, &control()),
        GuardOutcome::Rejected
    ));
}

#[test]
fn occurs_traverses_a_shared_rhs_without_exponential_revisits() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let mut rhs = fx.var("y");
    for _ in 0..64 {
        rhs = fx.add(rhs, rhs);
    }
    let eq = fx.equal(x, rhs);
    let problem = fx.finish(&[eq]);
    let ctl = control();
    let pos = positions(problem.nodes(), &mut Walk::new(&ctl)).unwrap();
    let polls = std::cell::Cell::new(0usize);
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let count = polls.get();
            polls.set(count + 1);
            if count >= 2 {
                std::time::Duration::from_secs(1)
            } else {
                std::time::Duration::ZERO
            }
        },
    );
    assert_eq!(
        occurs(x, rhs, problem.nodes(), &pos, &mut Walk::new(&stopped)),
        Ok(false)
    );
}

#[test]
fn reconstruction_composes_term_and_embedded_atom_substitutions() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let five = fx.const_(5);
    let rhs = fx.add(y, one);
    let def_x = fx.equal(x, rhs);
    let def_y = fx.equal(y, two);
    let atom = fx.ult(y, x);
    let sum = fx.add(x, y);
    let goal = fx.equal(sum, five);
    let disjunction = fx
        .arena
        .intern_ground(Operator::Or, fx.context.bool_sort(), &[atom, goal])
        .unwrap();
    let original = fx.finish(&[def_x, def_y, atom, disjunction]);
    let (transformed, record, candidate) = reconstructed(&original);
    #[cfg(not(feature = "certify"))]
    assert!(record.steps.iter().any(|step| step.constant == Some(true)));
    let restored = reconstruct(&original, &transformed, &candidate, &record, &control()).unwrap();
    assert_eq!(
        restored
            .nodes
            .iter()
            .find(|node| node.source == x)
            .unwrap()
            .bits,
        bits_of(3)
    );
    assert_eq!(
        restored
            .nodes
            .iter()
            .find(|node| node.source == y)
            .unwrap()
            .bits,
        bits_of(2)
    );
    assert!(matches!(
        guard(&original, &restored, &control()),
        GuardOutcome::Accepted
    ));
}

#[cfg(feature = "certify")]
#[test]
fn certified_embedded_conflict_remains_asserted_for_terminal_checking() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let atom = fx.ult(fx.var("x"), fx.var("y"));
    let negated = fx.not(atom);
    let problem = fx.finish(&[atom, negated]);
    let ctl = control();
    let mut walk = Walk::new(&ctl);
    let pos = positions(problem.nodes(), &mut walk).unwrap();
    let (polarity, steps) = find_embedded(&problem, &pos, &mut walk).unwrap();
    assert_eq!(polarity.get(&atom), Some(&true));
    assert_eq!(steps.len(), 1);
    let (rewritten, _) = apply_embedded(&problem, &polarity, &mut walk, &ctl).unwrap();
    assert_eq!(rewritten.roots().len(), 1);
    assert!(!sat(&rewritten));
    assert_eq!(
        decide_preprocessed(&problem, &budget(), &control()).unwrap(),
        BvOutcome::Unsatisfiable
    );
}
