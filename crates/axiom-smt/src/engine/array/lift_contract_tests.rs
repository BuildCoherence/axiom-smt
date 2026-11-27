use super::self_tests::{capture, default, lifted, rows, snapshot, solve_model, World};
use super::*;
use crate::query::{CheckLimits, LiveSignature};
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

#[test]
fn unused_constant_has_an_interpretation_but_no_ground_term_value() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let roots = [w.ne(w.e, w.f), w.eq(ai, w.f)];
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let Operator::Apply(b) = w.context.term(w.b).unwrap().operator else {
        unreachable!()
    };
    assert_eq!(model.value(w.b), None);
    assert_eq!(model.apply(b, &[]).unwrap(), model.value(w.a).unwrap());
    assert_eq!(default(&model, w.roles), model.value(w.e).unwrap());
    assert_ne!(model.value(w.f).unwrap(), default(&model, w.roles));
}

#[test]
fn omitted_unused_declaration_has_no_interpretation_or_ground_value() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let Operator::Apply(a) = w.context.term(w.a).unwrap().operator else {
        unreachable!()
    };
    let Operator::Apply(b) = w.context.term(w.b).unwrap().operator else {
        unreachable!()
    };
    let check = capture(
        &w.context,
        &[root],
        LiveSignature {
            sorts: vec![w.roles.array],
            declarations: vec![a],
            ..LiveSignature::default()
        },
    );
    let model = solve_model(&check).unwrap();
    assert_eq!(model.value(w.b), None);
    assert_eq!(model.apply(b, &[]), Err(ModelError::UnknownDeclaration(b)));
}

#[test]
fn distinct_index_cells_follow_domain_order_despite_reversed_input_terms() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let aj = w.select(w.a, w.j);
    let roots = [w.ne(w.e, w.f), w.eq(ai, w.f), w.eq(aj, w.f), w.ne(w.i, w.j)];
    let mut shape = w.shape(&roots);
    shape.indices[0].terms.reverse();
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    let expected: Vec<_> = model
        .domain(w.roles.index)
        .unwrap()
        .iter()
        .copied()
        .map(|i| {
            (
                i,
                model
                    .apply(w.roles.select, &[model.value(w.a).unwrap(), i])
                    .unwrap(),
            )
        })
        .filter(|&(_, e)| e != default(&model, w.roles))
        .collect();
    assert_eq!(rows(&out, model.value(w.a).unwrap()), expected);
}

#[test]
fn every_poll_can_stop_before_any_model_is_returned() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let aj = w.select(w.b, w.j);
    let roots = [
        w.eq(ai, w.e),
        w.eq(aj, w.f),
        w.ne(w.a, w.b),
        w.ne(w.i, w.j),
        w.ne(w.e, w.f),
    ];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let input = LiftInput {
        context: &w.context,
        roles: &[w.roles],
        shape: &shape,
        original: &check,
        check: &check,
        witnesses: &[(w.roles.index, &[w.i])],
    };
    let polls = Rc::new(Cell::new(0u64));
    let clock = Rc::clone(&polls);
    let limits = CheckLimits {
        timeout: Some(Duration::MAX),
        cancellation: None,
    };
    let counted = CheckControl::with_test_clock(&limits, move || {
        clock.set(clock.get() + 1);
        Duration::ZERO
    });
    assert!(lift(&input, &model, &LiftBudget::default(), &counted).is_ok());
    let total = polls.get();
    assert!(total > 20);
    for stop in 1..=total {
        let polls = Cell::new(0u64);
        let timed = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(stop)),
                cancellation: None,
            },
            move || {
                polls.set(polls.get() + 1);
                Duration::from_nanos(polls.get())
            },
        );
        assert_eq!(
            lift(&input, &model, &LiftBudget::default(), &timed),
            Err(LiftRefusal::Stopped(StopReason::TimedOut)),
            "stop at poll {stop} of {total}"
        );
    }
}

fn declaration(w: &World, term: Term) -> Declaration {
    let Operator::Apply(declaration) = w.context.term(term).unwrap().operator else {
        unreachable!()
    };
    declaration
}

#[test]
fn unused_sort_with_select_interpretation_has_empty_rows_and_its_shared_default() {
    let w = World::new();
    let shape = w.shape(&[]);
    let check = snapshot(&w.context, &[]);
    let model = solve_model(&check).unwrap();
    let output = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    let value = model.apply(declaration(&w, w.a), &[]).unwrap();
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: default(&model, w.roles),
            arrays: vec![ArrayRows {
                value,
                rows: vec![]
            }],
            unconstrained: vec![]
        }]
    );
    assert_eq!(model.apply(declaration(&w, w.b), &[]).unwrap(), value);
    assert_eq!(output.constants.len(), 6);
}

#[test]
fn unused_sort_without_select_or_constant_interpretations_uses_first_element_and_marks_unconstrained(
) {
    let w = World::new();
    let shape = w.shape(&[]);
    let original = snapshot(&w.context, &[]);
    let check = capture(
        &w.context,
        &[],
        LiveSignature {
            sorts: vec![w.roles.index, w.roles.element],
            declarations: [w.i, w.j, w.e, w.f]
                .map(|term| declaration(&w, term))
                .to_vec(),
            ..LiveSignature::default()
        },
    );
    let model = solve_model(&check).unwrap();
    let output = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: model.domain(w.roles.element).unwrap()[0],
            arrays: vec![],
            unconstrained: vec![
                UnconstrainedArray {
                    declaration: declaration(&w, w.a)
                },
                UnconstrainedArray {
                    declaration: declaration(&w, w.b)
                }
            ]
        }]
    );
    assert_eq!(output.constants.len(), 4);
}

#[test]
fn unused_sort_with_array_values_but_no_select_uses_first_element_default() {
    let w = World::new();
    let shape = w.shape(&[]);
    let original = snapshot(&w.context, &[]);
    let check = capture(
        &w.context,
        &[],
        LiveSignature {
            sorts: vec![w.roles.array, w.roles.index, w.roles.element],
            declarations: [w.a, w.b, w.i, w.j, w.e, w.f]
                .map(|term| declaration(&w, term))
                .to_vec(),
            ..LiveSignature::default()
        },
    );
    let model = solve_model(&check).unwrap();
    let output = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: model.domain(w.roles.element).unwrap()[0],
            arrays: vec![ArrayRows {
                value: model.apply(declaration(&w, w.a), &[]).unwrap(),
                rows: vec![]
            }],
            unconstrained: vec![]
        }]
    );
    assert_eq!(output.constants.len(), 6);
}

#[test]
fn unreached_constant_aliases_reached_value_and_shares_its_rows() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let roots = [w.ne(w.e, w.f), w.eq(ai, w.f)];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let output = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    let array_value = model.value(w.a).unwrap();
    assert_eq!(model.apply(declaration(&w, w.b), &[]).unwrap(), array_value);
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: model.value(w.e).unwrap(),
            arrays: vec![ArrayRows {
                value: array_value,
                rows: vec![(model.value(w.i).unwrap(), model.value(w.f).unwrap())]
            }],
            unconstrained: vec![]
        }]
    );
    assert_eq!(
        output
            .constants
            .iter()
            .find(|&&(d, _)| d == declaration(&w, w.b))
            .unwrap()
            .1,
        array_value
    );
}

#[test]
fn unreached_constant_without_a_reached_alias_has_no_rows_even_at_named_table_cells() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let roots = [w.ne(w.e, w.f), w.eq(ai, w.f)];
    let shape = w.shape(&roots);
    let original = snapshot(&w.context, &roots);
    let bi = w.select(w.b, w.i);
    let reduced = [roots[0], roots[1], w.ne(w.a, w.b), w.eq(bi, w.f)];
    let check = snapshot(&w.context, &reduced);
    let model = solve_model(&check).unwrap();
    let output = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    let a = model.value(w.a).unwrap();
    let b = model.value(w.b).unwrap();
    assert_ne!(a, b);
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: model.value(w.e).unwrap(),
            arrays: vec![
                ArrayRows {
                    value: a,
                    rows: vec![(model.value(w.i).unwrap(), model.value(w.f).unwrap())]
                },
                ArrayRows {
                    value: b,
                    rows: vec![]
                }
            ],
            unconstrained: vec![]
        }]
    );
}

#[test]
fn absent_element_domain_is_a_refusal_naming_the_sort() {
    let w = World::new();
    let shape = w.shape(&[]);
    let check = capture(&w.context, &[], LiveSignature::default());
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::MissingElementValue(w.roles.element))
    );
}

#[test]
fn table_missing_a_shape_group_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::Roles(w.roles.array))
    );
}

#[test]
fn table_disagreement_in_each_role_field_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    let mut wrong = [w.roles; 6];
    wrong[0].array = w.roles.index;
    wrong[1].index = w.roles.element;
    wrong[2].element = w.roles.index;
    wrong[3].select = w.roles.store;
    wrong[4].store = w.roles.select;
    wrong[5].constant_array = Some(w.roles.store);
    for roles in wrong {
        assert_eq!(
            lift(
                &LiftInput {
                    context: &w.context,
                    roles: &[roles],
                    shape: &shape,
                    original: &check,
                    check: &check,
                    witnesses: &[]
                },
                &model,
                &LiftBudget::default(),
                &super::self_tests::control()
            ),
            Err(LiftRefusal::Roles(w.roles.array))
        );
    }
}

#[test]
fn duplicate_role_group_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles, w.roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::Roles(w.roles.array))
    );
}

#[test]
fn shape_terms_must_have_their_group_sort() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    shape.arrays[0].terms.push(w.i);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::Roles(w.roles.array))
    );
}

#[test]
fn foreign_shape_term_is_a_typed_handle_refusal() {
    let mut w = World::new();
    let foreign = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    shape.arrays[0].terms.push(foreign.a);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::InvalidHandle(TermError::ForeignContext))
    );
}

#[test]
fn boolean_literal_is_not_a_constant_witness() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let root = w.eq(ai, w.e);
    let truth = w.context.bool_const(true).unwrap();
    let mut shape = w.shape(&[root]);
    shape.indices[0].sort = w.context.bool_sort();
    shape.arrays[0].roles.index = w.context.bool_sort();
    let roles = shape.arrays[0].roles;
    let check = snapshot(&w.context, &[root, truth]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[(w.context.bool_sort(), &[truth])]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::InvalidWitness(truth))
    );
}

#[test]
fn reached_sort_missing_select_is_refused_even_when_element_domain_exists() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = capture(
        &w.context,
        &[root],
        LiveSignature {
            sorts: vec![w.roles.array, w.roles.index, w.roles.element],
            declarations: [w.a, w.b, w.i, w.j, w.e, w.f]
                .map(|term| declaration(&w, term))
                .to_vec(),
            ..LiveSignature::default()
        },
    );
    let model = solve_model(&check).unwrap();
    assert!(!model.domain(w.roles.element).unwrap().is_empty());
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::MissingSelect(w.roles.select))
    );
}

#[test]
fn select_argument_signature_is_checked_when_result_sort_is_correct() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    let wrong = w
        .context
        .declare("read_one", &[w.roles.array], w.roles.element)
        .unwrap();
    shape.arrays[0].roles.select = wrong;
    let roles = shape.arrays[0].roles;
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[roles],
                shape: &shape,
                original: &check,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::SelectSignature(wrong))
    );
}

#[test]
fn array_constants_are_enumerated_through_final_context_declaration() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let c = crate::engine::array::test_support::constant(&mut w.context, "c", w.roles.array);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    let output = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    let value = model.value(w.a).unwrap();
    assert_eq!(
        output.arrays,
        vec![ArraySortModel {
            sort: w.roles.array,
            default: default(&model, w.roles),
            arrays: vec![ArrayRows {
                value,
                rows: vec![]
            }],
            unconstrained: vec![]
        }]
    );
    assert_eq!(output.constants.len(), 7);
    assert_eq!(
        output
            .constants
            .iter()
            .find(|&&(d, _)| d == declaration(&w, c))
            .unwrap()
            .1,
        value
    );
}

#[test]
fn missing_original_scalar_interpretation_is_a_typed_model_refusal() {
    let w = World::new();
    let shape = w.shape(&[]);
    let original = snapshot(&w.context, &[]);
    let check = capture(&w.context, &[], LiveSignature::default());
    let model = solve_model(&check).unwrap();
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &original,
                check: &check,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &super::self_tests::control()
        ),
        Err(LiftRefusal::Model(ModelError::UnknownDeclaration(
            declaration(&w, w.i)
        )))
    );
}

#[test]
fn lifting_completes_only_original_live_array_constants() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let live_array = declaration(&w, w.a);
    let retired_array = declaration(&w, w.b);
    let original = capture(
        &w.context,
        &[root],
        LiveSignature {
            sorts: vec![w.roles.array, w.roles.index, w.roles.element],
            declarations: vec![live_array],
            ..LiveSignature::default()
        },
    );
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    let shape = w.shape(&[root]);
    let output = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert!(output
        .constants
        .iter()
        .any(|(declaration, _)| *declaration == live_array));
    assert!(!output
        .constants
        .iter()
        .any(|(declaration, _)| *declaration == retired_array));
    assert!(output.arrays.iter().all(|sort| sort
        .unconstrained
        .iter()
        .all(|array| array.declaration != retired_array)));
}
