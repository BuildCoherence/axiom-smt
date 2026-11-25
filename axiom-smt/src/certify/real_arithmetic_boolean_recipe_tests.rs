use super::tests::*;
use super::*;

use crate::query::CheckLimits;

fn and_step() -> RealBooleanStep {
    RealBooleanStep::Gate {
        node: 5,
        output: lit(3, true),
        arguments: vec![lit(1, true), lit(2, true)].into_boxed_slice(),
        clauses: vec![
            vec![lit(3, false), lit(1, true)].into_boxed_slice(),
            vec![lit(3, false), lit(2, true)].into_boxed_slice(),
            vec![lit(3, true), lit(1, false), lit(2, false)].into_boxed_slice(),
        ]
        .into_boxed_slice(),
    }
}

#[test]
fn boolean_gate_checks_exact_clause_vector() {
    let mut context = conflict_context(usize::MAX);
    let mut step = and_step();
    let RealBooleanStep::Gate { clauses, .. } = &mut step else {
        unreachable!()
    };
    clauses[0][0].positive = true;
    assert_eq!(
        context.check_boolean_step(&step),
        Err(RealArithmeticRefusal::BooleanStepMismatch)
    );
    assert!(context.check_boolean_step(&and_step()).is_ok());
}

#[test]
fn boolean_gate_cannot_alias_its_input() {
    let mut context = conflict_context(usize::MAX);
    let mut step = and_step();
    let RealBooleanStep::Gate {
        output, clauses, ..
    } = &mut step
    else {
        unreachable!()
    };
    *output = lit(1, true);
    *clauses = vec![
        vec![lit(1, false), lit(1, true)].into_boxed_slice(),
        vec![lit(1, false), lit(2, true)].into_boxed_slice(),
        vec![lit(1, true), lit(1, false), lit(2, false)].into_boxed_slice(),
    ]
    .into_boxed_slice();
    assert_eq!(
        context.check_boolean_step(&step),
        Err(RealArithmeticRefusal::BooleanBinding)
    );
}

#[test]
fn assertion_roots_keep_original_occurrences() {
    let mut context = conflict_context(usize::MAX);
    context.check_boolean_step(&and_step()).unwrap();
    let accepted = RealBooleanStep::Assertion {
        position: 0,
        literal: lit(3, true),
        clause: vec![lit(3, true)].into_boxed_slice(),
    };
    assert!(context.check_boolean_step(&accepted).is_ok());
    let wrong = RealBooleanStep::Assertion {
        position: 1,
        literal: lit(3, true),
        clause: vec![lit(3, true)].into_boxed_slice(),
    };
    assert_eq!(
        context.check_boolean_step(&wrong),
        Err(RealArithmeticRefusal::RootMismatch)
    );
    let wrong = RealBooleanStep::Assertion {
        position: 0,
        literal: lit(3, false),
        clause: vec![lit(3, false)].into_boxed_slice(),
    };
    assert_eq!(
        context.check_boolean_step(&wrong),
        Err(RealArithmeticRefusal::RootMismatch)
    );
}

// A NOT gate's output is fixed by its single argument: the gate must reject
// any other output literal, not merely a missing or extra argument.
#[test]
fn not_step_rejects_non_inverted_output() {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Boolean, &[]),
        node(RealNodeKind::Not, RealSort::Boolean, &[1]),
    ];
    let mut context = RealArithmeticContext::new(
        nodes,
        roots(2),
        vec![0, 1],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context.bind_boolean_atom(1, lit(6, true)).unwrap();
    let step = RealBooleanStep::Gate {
        node: 2,
        output: lit(5, true),
        arguments: vec![lit(6, true)].into_boxed_slice(),
        clauses: Box::new([]),
    };
    assert_eq!(
        context.check_boolean_step(&step),
        Err(RealArithmeticRefusal::BooleanStepMismatch)
    );
    let inverted = RealBooleanStep::Gate {
        node: 2,
        output: lit(6, false),
        arguments: vec![lit(6, true)].into_boxed_slice(),
        clauses: Box::new([]),
    };
    assert!(context.check_boolean_step(&inverted).is_ok());
}

#[test]
fn bound_recipe_rejects_changed_side() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.bounds[0].side = LraSide::Lower;
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}

#[test]
fn bound_recipe_rejects_changed_strictness() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.bounds[0].strict = true;
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}

#[test]
fn bound_recipe_rejects_changed_variable() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.row = Some(1);
    recipe.bounds[0].variable = Some(1);
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::RowMismatch)
    );
}

#[test]
fn bound_recipe_rejects_changed_canonical_row() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.bounds[0].terms = vec![(0, q("1")), (1, q("1"))].into_boxed_slice();
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}
