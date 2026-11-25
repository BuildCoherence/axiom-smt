use super::self_tests::{
    capture, control, default, expected, lifted, rows, snapshot, solve_model, World,
};
use super::*;
use crate::engine::array::test_support;
use crate::query::{CancellationToken, CheckLimits, LiveSignature};

#[test]
fn constant_read_nowhere_has_no_rows_and_select_default() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    assert_eq!(out.arrays[0].default, default(&model, w.roles));
    assert_eq!(
        out.arrays[0].arrays,
        vec![ArrayRows {
            value: model.value(w.a).unwrap(),
            rows: vec![]
        }]
    );
}

#[test]
fn store_at_its_index_has_written_element_and_shared_default() {
    let mut w = World::new();
    let stored = w.store(w.a, w.i, w.e);
    let original_root = w.eq(w.b, stored);
    let original = snapshot(&w.context, &[original_root]);
    let shape = w.shape(&[original_root]);
    let read_a = w.select(w.a, w.i);
    let read_b = w.select(w.b, w.i);
    let read_s = w.select(stored, w.i);
    let roots = [
        original_root,
        w.eq(read_a, w.f),
        w.eq(read_b, w.e),
        w.eq(read_s, w.e),
        w.ne(w.e, w.f),
    ];
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert_ne!(model.value(w.a), model.value(w.b));
    assert_eq!(out.arrays[0].default, default(&model, w.roles));
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.f)])
    );
    assert_eq!(
        rows(&out, model.value(w.b).unwrap()),
        expected(&model, w.roles, &[(w.i, w.e)])
    );
}

#[test]
fn default_equal_cells_are_dropped_and_canonical_equality_sees_empty_rows() {
    let mut w = World::new();
    let read = w.select(w.a, w.i);
    let roots = [w.eq(read, w.e), w.eq(w.b, w.a)];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    assert_eq!(model.value(w.e).unwrap(), default(&model, w.roles));
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    let expected_empty = ArrayRows {
        value: model.value(w.a).unwrap(),
        rows: vec![],
    };
    assert_eq!(out.arrays[0].arrays, vec![expected_empty]);
    let overwritten = super::self_tests::array_from(&out, model.value(w.a).unwrap());
    assert_eq!(
        overwritten,
        super::self_tests::TotalArray {
            default: out.arrays[0].default,
            rows: vec![]
        }
    );
}

#[test]
fn equal_arrays_read_at_different_indices_share_one_complete_row_set() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let bj = w.select(w.b, w.j);
    let roots = [
        w.eq(w.a, w.b),
        w.ne(w.i, w.j),
        w.ne(w.e, w.f),
        w.eq(ai, w.e),
        w.eq(bj, w.f),
    ];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    assert_eq!(model.value(w.a), model.value(w.b));
    assert_eq!(
        out.arrays[0].arrays,
        vec![ArrayRows {
            value: model.value(w.a).unwrap(),
            rows: expected(&model, w.roles, &[(w.i, w.e), (w.j, w.f)])
        }]
    );
}

#[test]
fn different_array_values_use_one_default_and_keep_read_rows() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let bi = w.select(w.b, w.i);
    let roots = [w.ne(w.a, w.b), w.ne(w.e, w.f), w.eq(ai, w.e), w.eq(bi, w.f)];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    assert_eq!(out.arrays[0].arrays.len(), 2);
    assert_eq!(out.arrays[0].default, default(&model, w.roles));
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.e)])
    );
    assert_eq!(
        rows(&out, model.value(w.b).unwrap()),
        expected(&model, w.roles, &[(w.i, w.f)])
    );
}

#[test]
fn store_only_index_uses_existing_table_cell_without_original_select() {
    let mut w = World::new();
    let stored = w.store(w.a, w.i, w.e);
    let root = w.eq(w.b, stored);
    let shape = w.shape(&[root]);
    assert!(shape.arrays[0].selects.is_empty());
    let original = snapshot(&w.context, &[root]);
    let ai = w.select(w.a, w.i);
    let roots = [root, w.eq(ai, w.f), w.ne(w.e, w.f)];
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.f)])
    );
}

#[test]
fn store_only_index_without_table_cell_uses_default() {
    let mut w = World::new();
    let stored = w.store(w.a, w.i, w.e);
    let root = w.eq(w.b, stored);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    assert!(model
        .interpretations()
        .iter()
        .find(|f| f.declaration() == w.roles.select)
        .unwrap()
        .rows()
        .is_empty());
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    assert_eq!(rows(&out, model.value(w.a).unwrap()), &[]);
}

#[test]
fn table_cells_at_unnamed_values_never_become_rows() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let root = w.eq(ai, w.e);
    let shape = w.shape(&[root]);
    let original = snapshot(&w.context, &[root]);
    let aj = w.select(w.a, w.j);
    let roots = [root, w.eq(aj, w.f), w.ne(w.i, w.j), w.ne(w.e, w.f)];
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    assert_ne!(model.value(w.f).unwrap(), default(&model, w.roles));
    let out = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[],
    );
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.e)])
    );
    assert_eq!(
        super::self_tests::array_from(&out, model.value(w.a).unwrap())
            .read(model.value(w.j).unwrap()),
        default(&model, w.roles)
    );
}

#[test]
fn witnesses_add_cells_by_value_and_are_not_original_constants() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let root = w.eq(ai, w.e);
    let shape = w.shape(&[root]);
    let original = snapshot(&w.context, &[root]);
    let witness = test_support::constant(&mut w.context, "w", w.roles.index);
    let aw = w.select(w.a, witness);
    let roots = [root, w.eq(aw, w.f), w.ne(w.i, witness), w.ne(w.e, w.f)];
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(
        &w.context,
        &[w.roles],
        &shape,
        &original,
        &check,
        &model,
        &[(w.roles.index, &[witness])],
    );
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.e), (witness, w.f)])
    );
    assert_eq!(out.constants.len(), 6);
}

#[test]
fn equal_index_terms_deduplicate_cells_and_sort_by_domain_value() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let aj = w.select(w.a, w.j);
    let roots = [w.eq(w.i, w.j), w.eq(ai, w.f), w.eq(aj, w.f), w.ne(w.e, w.f)];
    let mut shape = w.shape(&roots);
    shape.indices[0].terms.reverse();
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.f)])
    );
}

#[test]
fn two_sorts_use_their_own_select_defaults_and_rows() {
    let mut w = World::new();
    let array2 = w.context.fresh_sort("B").unwrap();
    let index2 = w.context.fresh_sort("J").unwrap();
    let element2 = w.context.fresh_sort("F").unwrap();
    let roles2 = test_support::roles(&mut w.context, array2, index2, element2);
    let b2 = test_support::constant(&mut w.context, "b2", array2);
    let j2 = test_support::constant(&mut w.context, "j2", index2);
    let f2 = test_support::constant(&mut w.context, "f2", element2);
    let ai = w.select(w.a, w.i);
    let b2j = w.context.apply(roles2.select, &[b2, j2]).unwrap();
    let roots = [w.eq(ai, w.e), w.eq(b2j, f2)];
    let shape = test_support::check(&w.context, &roots, &[w.roles, roles2]).unwrap();
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let out = lifted(
        &w.context,
        &[w.roles, roles2],
        &shape,
        &check,
        &check,
        &model,
        &[],
    );
    assert_eq!(out.arrays.len(), 2);
    assert_eq!(out.arrays[0].default, default(&model, w.roles));
    assert_eq!(out.arrays[1].default, default(&model, roles2));
    assert_eq!(
        rows(&out, model.value(b2).unwrap()),
        expected(&model, roles2, &[(j2, f2)])
    );
}

#[test]
fn non_array_constants_pass_through_including_unread_constants() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = snapshot(&w.context, &[root]);
    let model = solve_model(&check).unwrap();
    let out = lifted(&w.context, &[w.roles], &shape, &check, &check, &model, &[]);
    for &(declaration, value) in &out.constants {
        assert_eq!(value, model.apply(declaration, &[]).unwrap());
    }
    assert_eq!(out.constants.len(), 6);
}

fn refusal(
    w: &World,
    roots: &[Term],
    shape: &AdmittedShape,
    witnesses: &[(Sort, &[Term])],
) -> Result<LiftedModel, LiftRefusal> {
    let roles: Vec<_> = shape.arrays.iter().map(|array| array.roles).collect();
    let check = snapshot(&w.context, roots);
    let model = solve_model(&check).unwrap();
    lift(
        &LiftInput {
            context: &w.context,
            roles: &roles,
            shape,
            original: &check,
            check: &check,
            witnesses,
        },
        &model,
        &LiftBudget::default(),
        &control(),
    )
}

#[test]
fn missing_array_term_is_refused_even_when_constant_interpretation_exists() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    shape.arrays[0].terms.push(w.b);
    assert_eq!(
        refusal(&w, &[root], &shape, &[]),
        Err(LiftRefusal::MissingValue(w.b))
    );
}

#[test]
fn missing_index_term_is_refused_without_substituting_a_default() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let root = w.eq(ai, w.e);
    let mut shape = w.shape(&[root]);
    shape.indices[0].terms.push(w.j);
    assert_eq!(
        refusal(&w, &[root], &shape, &[]),
        Err(LiftRefusal::MissingValue(w.j))
    );
}

#[test]
fn missing_select_interpretation_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let check = capture(
        &w.context,
        &[root],
        LiveSignature {
            sorts: vec![w.roles.array],
            declarations: vec![match w.context.term(w.a).unwrap().operator {
                Operator::Apply(d) => d,
                _ => unreachable!(),
            }],
            ..LiveSignature::default()
        },
    );
    let original = check.clone();
    let model = solve_model(&check).unwrap();
    let result = lift(
        &LiftInput {
            context: &w.context,
            roles: &[w.roles],
            shape: &shape,
            original: &original,
            check: &check,
            witnesses: &[],
        },
        &model,
        &LiftBudget::default(),
        &control(),
    );
    assert_eq!(result, Err(LiftRefusal::MissingSelect(w.roles.select)));
}

#[test]
fn select_with_wrong_argument_signature_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    shape.arrays[0].roles.select = w.roles.store;
    assert_eq!(
        refusal(&w, &[root], &shape, &[]),
        Err(LiftRefusal::SelectSignature(w.roles.store))
    );
}

#[test]
fn select_with_wrong_result_signature_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let mut shape = w.shape(&[root]);
    let wrong = w
        .context
        .declare("wrong", &[w.roles.array, w.roles.index], w.roles.index)
        .unwrap();
    shape.arrays[0].roles.select = wrong;
    assert_eq!(
        refusal(&w, &[root], &shape, &[]),
        Err(LiftRefusal::SelectSignature(wrong))
    );
}

#[test]
fn nonconstant_witness_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let fun = w
        .context
        .declare("g", &[w.roles.index], w.roles.index)
        .unwrap();
    let term = w.context.apply(fun, &[w.i]).unwrap();
    let term_root = w.eq(term, w.i);
    assert_eq!(
        refusal(&w, &[root, term_root], &shape, &[(w.roles.index, &[term])]),
        Err(LiftRefusal::InvalidWitness(term))
    );
}

#[test]
fn wrong_sort_witness_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let e_root = w.eq(w.e, w.e);
    let shape = w.shape(&[root]);
    assert_eq!(
        refusal(&w, &[root, e_root], &shape, &[(w.roles.index, &[w.e])]),
        Err(LiftRefusal::InvalidWitness(w.e))
    );
}

#[test]
fn uncaptured_witness_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    assert_eq!(
        refusal(&w, &[root], &shape, &[(w.roles.index, &[w.i])]),
        Err(LiftRefusal::InvalidWitness(w.i))
    );
}

#[test]
fn witness_group_of_unregistered_sort_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let e_root = w.eq(w.e, w.e);
    let shape = w.shape(&[root]);
    assert_eq!(
        refusal(&w, &[root, e_root], &shape, &[(w.roles.element, &[w.e])]),
        Err(LiftRefusal::InvalidWitness(w.e))
    );
}

#[test]
fn stale_model_from_an_identical_earlier_capture_is_refused() {
    let mut w = World::new();
    let root = w.eq(w.a, w.a);
    let shape = w.shape(&[root]);
    let first = snapshot(&w.context, &[root]);
    let second = snapshot(&w.context, &[root]);
    let model = solve_model(&first).unwrap();
    assert!(!first.same_capture(&second));
    assert_eq!(
        lift(
            &LiftInput {
                context: &w.context,
                roles: &[w.roles],
                shape: &shape,
                original: &first,
                check: &second,
                witnesses: &[]
            },
            &model,
            &LiftBudget::default(),
            &control()
        ),
        Err(LiftRefusal::WrongCapture)
    );
    assert!(lift(
        &LiftInput {
            context: &w.context,
            roles: &[w.roles],
            shape: &shape,
            original: &first,
            check: &first.clone(),
            witnesses: &[]
        },
        &model,
        &LiftBudget::default(),
        &control()
    )
    .is_ok());
}

#[test]
fn row_bound_refuses_after_a_complete_first_cell_without_partial_output() {
    let mut w = World::new();
    let ai = w.select(w.a, w.i);
    let aj = w.select(w.a, w.j);
    let roots = [w.eq(ai, w.e), w.eq(aj, w.f), w.ne(w.i, w.j), w.ne(w.e, w.f)];
    let shape = w.shape(&roots);
    let check = snapshot(&w.context, &roots);
    let model = solve_model(&check).unwrap();
    let input = LiftInput {
        context: &w.context,
        roles: &[w.roles],
        shape: &shape,
        original: &check,
        check: &check,
        witnesses: &[],
    };
    assert_eq!(
        lift(&input, &model, &LiftBudget { rows: 1 }, &control()),
        Err(LiftRefusal::Incomplete {
            bound: LiftBound::Rows,
            operation: LiftOperation::Lift
        })
    );
    let out = lift(&input, &model, &LiftBudget { rows: 2 }, &control()).unwrap();
    assert_eq!(
        rows(&out, model.value(w.a).unwrap()),
        expected(&model, w.roles, &[(w.i, w.e), (w.j, w.f)])
    );
}

#[test]
fn cancellation_is_a_typed_stop_and_empty_input_spends_no_cells() {
    let w = World::new();
    let shape = test_support::check(&w.context, &[], &[w.roles]).unwrap();
    let check = snapshot(&w.context, &[]);
    let model = solve_model(&check).unwrap();
    let input = LiftInput {
        context: &w.context,
        roles: &[w.roles],
        shape: &shape,
        original: &check,
        check: &check,
        witnesses: &[],
    };
    assert!(lift(&input, &model, &LiftBudget { rows: 0 }, &control()).is_ok());
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert_eq!(
        lift(&input, &model, &LiftBudget::default(), &stopped),
        Err(LiftRefusal::Stopped(StopReason::Cancelled))
    );
}
