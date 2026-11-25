//! Hand-checked truth values and every refusal of the independent array evaluator.

use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::super::candidate::ExactValue;
use super::{
    ArrayEvaluator, ArrayModel, ArrayRole, ArrayRow, ArrayValue, EvalValue, EvaluationBudget,
    Refusal, ScalarValue, Verdict,
};

fn ui(sort: Sort, ordinal: u32) -> ScalarValue {
    ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal })
}

fn declare_const(context: &mut Context, name: &str, sort: Sort) -> Term {
    let declaration = context.declare(name, &[], sort).unwrap();
    context.apply(declaration, &[]).unwrap()
}

/// The declared sorts, symbols and constants of the standard fixture. It is `Copy` so a test can
/// build terms against the context and then evaluate them without holding either borrow at once.
#[derive(Clone, Copy)]
struct Decls {
    index_sort: Sort,
    element_sort: Sort,
    array_sort: Sort,
    select: Declaration,
    store: Declaration,
    const_array: Declaration,
    foreign: Declaration,
    a: Term,
    b: Term,
    c0: Term,
    c1: Term,
    e0: Term,
    e1: Term,
    p: Term,
    x: Term,
}

impl Decls {
    fn select(&self, context: &mut Context, array: Term, index: Term) -> Term {
        context.apply(self.select, &[array, index]).unwrap()
    }

    fn store(&self, context: &mut Context, array: Term, index: Term, element: Term) -> Term {
        context.apply(self.store, &[array, index, element]).unwrap()
    }

    fn const_array(&self, context: &mut Context, element: Term) -> Term {
        context.apply(self.const_array, &[element]).unwrap()
    }

    fn foreign(&self, context: &mut Context, index: Term) -> Term {
        context.apply(self.foreign, &[index]).unwrap()
    }

    fn eq(&self, context: &mut Context, left: Term, right: Term) -> Term {
        context.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn distinct(&self, context: &mut Context, arguments: &[Term]) -> Term {
        context.construct(Operator::Distinct, arguments).unwrap()
    }

    fn ite(&self, context: &mut Context, condition: Term, then: Term, otherwise: Term) -> Term {
        context
            .construct(Operator::Ite, &[condition, then, otherwise])
            .unwrap()
    }

    fn and(&self, context: &mut Context, arguments: &[Term]) -> Term {
        context.construct(Operator::And, arguments).unwrap()
    }

    fn not(&self, context: &mut Context, operand: Term) -> Term {
        context.construct(Operator::Not, &[operand]).unwrap()
    }

    fn idx0(&self) -> ScalarValue {
        ui(self.index_sort, 0)
    }

    fn idx1(&self) -> ScalarValue {
        ui(self.index_sort, 1)
    }

    fn elt0(&self) -> ScalarValue {
        ui(self.element_sort, 0)
    }

    fn elt1(&self) -> ScalarValue {
        ui(self.element_sort, 1)
    }

    fn arr_value(&self, default: ScalarValue, rows: &[(ScalarValue, ScalarValue)]) -> ArrayValue {
        let rows = rows
            .iter()
            .map(|&(index, element)| ArrayRow { index, element })
            .collect::<Vec<_>>();
        ArrayValue::from_sample(default, &rows)
    }

    fn arr(&self, default: ScalarValue, rows: &[(ScalarValue, ScalarValue)]) -> EvalValue {
        EvalValue::Array(self.arr_value(default, rows))
    }

    fn role(&self) -> ArrayRole {
        ArrayRole {
            array_sort: self.array_sort,
            index_sort: self.index_sort,
            element_sort: self.element_sort,
            select: self.select,
            store: self.store,
            const_array: Some(self.const_array),
        }
    }

    fn model(&self, a: EvalValue, b: EvalValue, p: bool) -> ArrayModel {
        ArrayModel::new(vec![
            super::ModelEntry {
                constant: self.a,
                value: a,
            },
            super::ModelEntry {
                constant: self.b,
                value: b,
            },
            super::ModelEntry {
                constant: self.c0,
                value: EvalValue::Scalar(self.idx0()),
            },
            super::ModelEntry {
                constant: self.c1,
                value: EvalValue::Scalar(self.idx1()),
            },
            super::ModelEntry {
                constant: self.e0,
                value: EvalValue::Scalar(self.elt0()),
            },
            super::ModelEntry {
                constant: self.e1,
                value: EvalValue::Scalar(self.elt1()),
            },
            super::ModelEntry {
                constant: self.p,
                value: EvalValue::Scalar(ScalarValue::Boolean(p)),
            },
        ])
    }

    fn eval(
        &self,
        context: &Context,
        assertions: &[Term],
        assumptions: &[Term],
        a: EvalValue,
        b: EvalValue,
        p: bool,
    ) -> Verdict {
        let model = self.model(a, b, p);
        let evaluator =
            ArrayEvaluator::new(context, super::RoleTable::new(vec![self.role()]), model);
        evaluator.evaluate(
            assertions,
            assumptions,
            EvaluationBudget::default(),
            &CheckControl::new(&CheckLimits::default()),
        )
    }
}

fn build_fixture() -> (Context, Decls) {
    let mut context = Context::new();
    let index_sort = context.fresh_sort("I").unwrap();
    let element_sort = context.fresh_sort("E").unwrap();
    let array_sort = context.fresh_sort("A").unwrap();
    let select = context
        .declare("select", &[array_sort, index_sort], element_sort)
        .unwrap();
    let store = context
        .declare("store", &[array_sort, index_sort, element_sort], array_sort)
        .unwrap();
    let const_array = context
        .declare("const-array", &[element_sort], array_sort)
        .unwrap();
    let foreign = context
        .declare("foreign", &[index_sort], index_sort)
        .unwrap();
    let bool_sort = context.bool_sort();
    let a = declare_const(&mut context, "a", array_sort);
    let b = declare_const(&mut context, "b", array_sort);
    let c0 = declare_const(&mut context, "c0", index_sort);
    let c1 = declare_const(&mut context, "c1", index_sort);
    let e0 = declare_const(&mut context, "e0", element_sort);
    let e1 = declare_const(&mut context, "e1", element_sort);
    let p = declare_const(&mut context, "p", bool_sort);
    let x = declare_const(&mut context, "x", index_sort);
    (
        context,
        Decls {
            index_sort,
            element_sort,
            array_sort,
            select,
            store,
            const_array,
            foreign,
            a,
            b,
            c0,
            c1,
            e0,
            e1,
            p,
            x,
        },
    )
}

fn valid(verdict: Verdict) {
    assert_eq!(verdict, Verdict::Valid);
}

fn false_assertion_0(verdict: Verdict) {
    assert_eq!(verdict, Verdict::FalseAssertion { position: 0 });
}

fn refused(verdict: Verdict, expected: Refusal) {
    assert_eq!(verdict, Verdict::Refused(expected));
}

#[test]
fn select_of_a_row_reads_that_row() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn select_without_a_row_reads_the_default() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c1);
    let term = d.eq(&mut context, selected, d.e1);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt1(), &[(d.idx0(), d.elt0())]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn store_then_select_at_the_same_index_reads_the_new_value() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let selected = d.select(&mut context, stored, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn store_then_select_at_another_index_keeps_the_default() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let selected = d.select(&mut context, stored, d.c1);
    let term = d.eq(&mut context, selected, d.e0);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn a_wrong_store_value_is_a_false_assertion() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let selected = d.select(&mut context, stored, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn a_later_store_wins_over_an_earlier_one_at_the_same_index_value() {
    let (mut context, d) = build_fixture();
    // c1 carries c0's value, so the two stores alias one index row.
    let first = d.store(&mut context, d.a, d.c0, d.e0);
    let second = d.store(&mut context, first, d.c1, d.e1);
    let selected = d.select(&mut context, second, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: d.a,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.b,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.c0,
            value: EvalValue::Scalar(d.idx0()),
        },
        super::ModelEntry {
            constant: d.c1,
            value: EvalValue::Scalar(d.idx0()),
        },
        super::ModelEntry {
            constant: d.e0,
            value: EvalValue::Scalar(d.elt0()),
        },
        super::ModelEntry {
            constant: d.e1,
            value: EvalValue::Scalar(d.elt1()),
        },
        super::ModelEntry {
            constant: d.p,
            value: EvalValue::Scalar(ScalarValue::Boolean(true)),
        },
    ]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![d.role()]), model);
    valid(evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    ));
}

#[test]
fn storing_a_value_already_present_leaves_the_array_equal() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let term = d.eq(&mut context, stored, d.b);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        true,
    ));
}

#[test]
fn storing_the_default_over_a_row_drops_that_row() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e0);
    let term = d.eq(&mut context, stored, d.b);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn equal_rows_with_different_defaults_are_unequal() {
    let (mut context, d) = build_fixture();
    let term = d.eq(&mut context, d.a, d.b);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        d.arr(d.elt1(), &[(d.idx0(), d.elt1())]),
        true,
    ));
}

#[test]
fn a_default_equal_row_is_dropped_so_the_arrays_are_equal() {
    let (mut context, d) = build_fixture();
    let term = d.eq(&mut context, d.a, d.b);
    // a carries a row equal to its own default; b does not. After normalization they agree.
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1()), (d.idx1(), d.elt0())]),
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        true,
    ));
}

#[test]
fn commuted_stores_at_different_indices_are_equal() {
    let (mut context, d) = build_fixture();
    let one_first = d.store(&mut context, d.a, d.c0, d.e1);
    let one = d.store(&mut context, one_first, d.c1, d.e0);
    let two_first = d.store(&mut context, d.a, d.c1, d.e0);
    let two = d.store(&mut context, two_first, d.c0, d.e1);
    let term = d.eq(&mut context, one, two);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn stores_at_the_same_index_with_different_values_are_unequal() {
    let (mut context, d) = build_fixture();
    let one_first = d.store(&mut context, d.a, d.c0, d.e1);
    let one = d.store(&mut context, one_first, d.c0, d.e0);
    let two_first = d.store(&mut context, d.a, d.c0, d.e0);
    let two = d.store(&mut context, two_first, d.c0, d.e1);
    let term = d.eq(&mut context, one, two);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn distinct_over_three_arrays_with_two_equal_is_false() {
    let (mut context, d) = build_fixture();
    let third = d.store(&mut context, d.a, d.c1, d.e1);
    let term = d.distinct(&mut context, &[d.a, d.b, third]);
    // a and b are equal, so the three-way distinct is false.
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn distinct_over_three_arrays_all_different_is_true() {
    let (mut context, d) = build_fixture();
    let third = d.store(&mut context, d.a, d.c1, d.e1);
    let term = d.distinct(&mut context, &[d.a, d.b, third]);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt1(), &[]),
        true,
    ));
}

#[test]
fn chained_equality_under_a_conjunction_is_true() {
    let (mut context, d) = build_fixture();
    let left = d.eq(&mut context, d.a, d.b);
    let right = d.eq(&mut context, d.b, d.a);
    let term = d.and(&mut context, &[left, right]);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn ite_of_array_sort_under_a_select_picks_the_branch() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let chosen = d.ite(&mut context, d.p, stored, d.b);
    let selected = d.select(&mut context, chosen, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt1(), &[]),
        true,
    ));
}

#[test]
fn ite_of_array_sort_under_a_store_picks_the_branch() {
    let (mut context, d) = build_fixture();
    let chosen = d.ite(&mut context, d.p, d.a, d.b);
    let left = d.store(&mut context, chosen, d.c0, d.e1);
    let right = d.store(&mut context, d.a, d.c0, d.e1);
    let term = d.eq(&mut context, left, right);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt1(), &[]),
        true,
    ));
}

#[test]
fn ite_selects_the_false_branch_when_the_condition_is_false() {
    let (mut context, d) = build_fixture();
    let chosen = d.ite(&mut context, d.p, d.a, d.b);
    let selected = d.select(&mut context, chosen, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    // p is false, so the else branch (b, default elt1) is chosen.
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt1(), &[]),
        false,
    ));
}

#[test]
fn select_whose_index_is_itself_a_select() {
    // Element sort equals index sort so select(b, c0) yields a usable index.
    let mut context = Context::new();
    let index_sort = context.fresh_sort("I").unwrap();
    let array_sort = context.fresh_sort("A").unwrap();
    let select = context
        .declare("select", &[array_sort, index_sort], index_sort)
        .unwrap();
    let store = context
        .declare("store", &[array_sort, index_sort, index_sort], array_sort)
        .unwrap();
    let a = declare_const(&mut context, "a", array_sort);
    let b = declare_const(&mut context, "b", array_sort);
    let c0 = declare_const(&mut context, "c0", index_sort);
    let c1 = declare_const(&mut context, "c1", index_sort);
    let idx0 = ui(index_sort, 0);
    let idx1 = ui(index_sort, 1);
    let inner = context.apply(select, &[b, c0]).unwrap();
    let outer = context.apply(select, &[a, inner]).unwrap();
    let term = context.construct(Operator::Equal, &[outer, c1]).unwrap();
    let b_value = ArrayValue::from_sample(
        idx0,
        &[ArrayRow {
            index: idx0,
            element: idx1,
        }],
    );
    let a_value = ArrayValue::from_sample(
        idx0,
        &[ArrayRow {
            index: idx1,
            element: idx1,
        }],
    );
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: a,
            value: EvalValue::Array(a_value),
        },
        super::ModelEntry {
            constant: b,
            value: EvalValue::Array(b_value),
        },
        super::ModelEntry {
            constant: c0,
            value: EvalValue::Scalar(idx0),
        },
        super::ModelEntry {
            constant: c1,
            value: EvalValue::Scalar(idx1),
        },
    ]);
    let role = ArrayRole {
        array_sort,
        index_sort,
        element_sort: index_sort,
        select,
        store,
        const_array: None,
    };
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![role]), model);
    valid(evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    ));
}

#[test]
fn two_array_sorts_in_one_problem() {
    let mut context = Context::new();
    let i1 = context.fresh_sort("I1").unwrap();
    let e1 = context.fresh_sort("E1").unwrap();
    let a1 = context.fresh_sort("A1").unwrap();
    let i2 = context.fresh_sort("I2").unwrap();
    let e2 = context.fresh_sort("E2").unwrap();
    let a2 = context.fresh_sort("A2").unwrap();
    let sel1 = context.declare("s1", &[a1, i1], e1).unwrap();
    let sto1 = context.declare("t1", &[a1, i1, e1], a1).unwrap();
    let sel2 = context.declare("s2", &[a2, i2], e2).unwrap();
    let sto2 = context.declare("t2", &[a2, i2, e2], a2).unwrap();
    let x1 = declare_const(&mut context, "x1", a1);
    let x2 = declare_const(&mut context, "x2", a2);
    let i1c = declare_const(&mut context, "i1c", i1);
    let i2c = declare_const(&mut context, "i2c", i2);
    let e1c = declare_const(&mut context, "e1c", e1);
    let e2c = declare_const(&mut context, "e2c", e2);
    let r1 = ArrayRole {
        array_sort: a1,
        index_sort: i1,
        element_sort: e1,
        select: sel1,
        store: sto1,
        const_array: None,
    };
    let r2 = ArrayRole {
        array_sort: a2,
        index_sort: i2,
        element_sort: e2,
        select: sel2,
        store: sto2,
        const_array: None,
    };
    let v1 = ArrayValue::from_sample(
        ui(e1, 0),
        &[ArrayRow {
            index: ui(i1, 0),
            element: ui(e1, 1),
        }],
    );
    let v2 = ArrayValue::from_sample(ui(e2, 1), &[]);
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: x1,
            value: EvalValue::Array(v1),
        },
        super::ModelEntry {
            constant: x2,
            value: EvalValue::Array(v2),
        },
        super::ModelEntry {
            constant: i1c,
            value: EvalValue::Scalar(ui(i1, 0)),
        },
        super::ModelEntry {
            constant: i2c,
            value: EvalValue::Scalar(ui(i2, 0)),
        },
        super::ModelEntry {
            constant: e1c,
            value: EvalValue::Scalar(ui(e1, 1)),
        },
        super::ModelEntry {
            constant: e2c,
            value: EvalValue::Scalar(ui(e2, 1)),
        },
    ]);
    let t1 = context.apply(sel1, &[x1, i1c]).unwrap();
    let t2 = context.apply(sel2, &[x2, i2c]).unwrap();
    let first = context.construct(Operator::Equal, &[t1, e1c]).unwrap();
    let second = context.construct(Operator::Equal, &[t2, e2c]).unwrap();
    let term = context.construct(Operator::And, &[first, second]).unwrap();
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![r1, r2]), model);
    valid(evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    ));
}

#[test]
fn a_false_assumption_is_reported_while_every_assertion_is_true() {
    let (mut context, d) = build_fixture();
    let assertion = {
        let selected = d.select(&mut context, d.a, d.c0);
        d.eq(&mut context, selected, d.e0)
    };
    let assumption = {
        let selected = d.select(&mut context, d.a, d.c0);
        d.eq(&mut context, selected, d.e1)
    };
    let verdict = d.eval(
        &context,
        &[assertion],
        &[assumption],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    );
    assert_eq!(verdict, Verdict::FalseAssumption { position: 0 });
}

#[test]
fn a_scalar_equality_at_the_element_sort_is_decided_by_value() {
    let (mut context, d) = build_fixture();
    let same = d.eq(&mut context, d.e0, d.e0);
    let different = d.eq(&mut context, d.e0, d.e1);
    valid(d.eval(
        &context,
        &[same],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
    false_assertion_0(d.eval(
        &context,
        &[different],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn not_of_a_true_equality_is_false() {
    let (mut context, d) = build_fixture();
    let equality = d.eq(&mut context, d.a, d.b);
    let negated = d.not(&mut context, equality);
    false_assertion_0(d.eval(
        &context,
        &[negated],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn and_of_a_true_and_a_false_original_is_false() {
    let (mut context, d) = build_fixture();
    let true_one = {
        let selected = d.select(&mut context, d.a, d.c0);
        d.eq(&mut context, selected, d.e0)
    };
    let false_one = d.eq(&mut context, d.a, d.b);
    let term = d.and(&mut context, &[true_one, false_one]);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt1(), &[]),
        true,
    ));
}

#[test]
fn distinct_over_two_equal_arrays_is_false() {
    let (mut context, d) = build_fixture();
    let term = d.distinct(&mut context, &[d.a, d.b]);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn a_constant_array_term_is_refused() {
    let (mut context, d) = build_fixture();
    let constant = d.const_array(&mut context, d.e0);
    let selected = d.select(&mut context, constant, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    refused(
        d.eval(
            &context,
            &[term],
            &[],
            d.arr(d.elt0(), &[]),
            d.arr(d.elt0(), &[]),
            true,
        ),
        Refusal::ConstantArrayTerm(constant),
    );
}

#[test]
fn a_foreign_function_is_refused() {
    let (mut context, d) = build_fixture();
    let applied = d.foreign(&mut context, d.c0);
    let selected = d.select(&mut context, d.a, applied);
    let term = d.eq(&mut context, selected, d.e0);
    refused(
        d.eval(
            &context,
            &[term],
            &[],
            d.arr(d.elt0(), &[]),
            d.arr(d.elt0(), &[]),
            true,
        ),
        Refusal::ForeignFunction(applied),
    );
}

#[test]
fn an_unnamed_array_sort_is_refused() {
    let (mut context, d) = build_fixture();
    // x has index sort but the model gives it an array value the role table does not name.
    let selected = d.select(&mut context, d.a, d.x);
    let term = d.eq(&mut context, selected, d.e0);
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: d.a,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.x,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.e0,
            value: EvalValue::Scalar(d.elt0()),
        },
    ]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![d.role()]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    );
    let expected = Refusal::UnnamedArraySort {
        term: d.x,
        sort: d.index_sort,
    };
    assert_eq!(verdict, Verdict::Refused(expected));
}

#[test]
fn a_role_mismatch_is_refused() {
    let (mut context, d) = build_fixture();
    // The role names the element sort as the index sort, so the well-sorted select mismatches.
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    let wrong_role = ArrayRole {
        array_sort: d.array_sort,
        index_sort: d.element_sort,
        element_sort: d.element_sort,
        select: d.select,
        store: d.store,
        const_array: Some(d.const_array),
    };
    let model = d.model(d.arr(d.elt0(), &[]), d.arr(d.elt0(), &[]), true);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![wrong_role]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    );
    assert_eq!(verdict, Verdict::Refused(Refusal::RoleMismatch(selected)));
}

#[test]
fn a_constant_with_no_value_is_refused() {
    let (mut context, d) = build_fixture();
    // The model omits c0, which the assertion reads.
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: d.a,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.e0,
            value: EvalValue::Scalar(d.elt0()),
        },
    ]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![d.role()]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    );
    assert_eq!(
        verdict,
        Verdict::Refused(Refusal::MissingConstantValue(d.c0))
    );
}

#[test]
fn a_row_with_the_wrong_sort_is_refused() {
    let (mut context, d) = build_fixture();
    // The row's index carries an element-sort value, not an index-sort value.
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    refused(
        d.eval(
            &context,
            &[term],
            &[],
            d.arr(d.elt0(), &[(d.elt0(), d.elt1())]),
            d.arr(d.elt0(), &[]),
            true,
        ),
        Refusal::RowSortMismatch(d.a),
    );
}

#[test]
fn two_rows_naming_one_index_with_different_elements_are_refused() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    // A second row that returns the index to the default is still a second element for it.
    for rows in [
        [(d.idx0(), d.elt1()), (d.idx0(), d.elt0())],
        [(d.idx0(), d.elt0()), (d.idx0(), d.elt1())],
    ] {
        refused(
            d.eval(
                &context,
                &[term],
                &[],
                d.arr(d.elt0(), &rows),
                d.arr(d.elt0(), &[]),
                true,
            ),
            Refusal::ConflictingRows(d.a),
        );
    }
}

#[test]
fn a_row_given_twice_with_one_element_is_one_row() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let reads_the_row = d.eq(&mut context, selected, d.e1);
    let same_array = d.eq(&mut context, d.a, d.b);
    valid(d.eval(
        &context,
        &[reads_the_row, same_array],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1()), (d.idx0(), d.elt1())]),
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        true,
    ));
}

#[test]
fn a_scalar_with_the_wrong_sort_is_refused() {
    let (mut context, d) = build_fixture();
    // c0 is declared index-sort but the model gives it an element-sort value.
    let selected = d.select(&mut context, d.a, d.c0);
    let term = d.eq(&mut context, selected, d.e0);
    let model = ArrayModel::new(vec![
        super::ModelEntry {
            constant: d.a,
            value: d.arr(d.elt0(), &[]),
        },
        super::ModelEntry {
            constant: d.c0,
            value: EvalValue::Scalar(d.elt0()),
        },
        super::ModelEntry {
            constant: d.e0,
            value: EvalValue::Scalar(d.elt0()),
        },
    ]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![d.role()]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    );
    let expected = Refusal::ValueSortMismatch {
        term: d.c0,
        sort: d.index_sort,
    };
    assert_eq!(verdict, Verdict::Refused(expected));
}

#[test]
fn a_later_store_wins_at_the_same_index() {
    let (mut context, d) = build_fixture();
    // Two stores at the same index term c0; the later value e1 must win over the earlier e0.
    let stored = {
        let inner = d.store(&mut context, d.a, d.c0, d.e0);
        d.store(&mut context, inner, d.c0, d.e1)
    };
    let selected = d.select(&mut context, stored, d.c0);
    let term = d.eq(&mut context, selected, d.e1);
    valid(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn an_extra_row_on_one_side_makes_the_arrays_unequal() {
    let (mut context, d) = build_fixture();
    // b carries a row that a does not; that extra row makes the arrays unequal.
    let term = d.eq(&mut context, d.a, d.b);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        true,
    ));
}

#[test]
fn distinct_with_a_repeated_non_adjacent_term_is_false() {
    let (mut context, d) = build_fixture();
    // a appears in positions 0 and 2; the repeated non-adjacent pair makes distinct false.
    let third = d.store(&mut context, d.a, d.c1, d.e1);
    let term = d.distinct(&mut context, &[d.a, third, d.a]);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn distinct_terms_of_one_sort_evaluate_independently() {
    let (mut context, d) = build_fixture();
    // select(stored, c0) is e1 and select(stored, c1) is e0: two distinct element-sort terms with
    // different values. A memo that does not key on the term's identity conflates them, flipping
    // this false original to true.
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let first = d.select(&mut context, stored, d.c0);
    let second = d.select(&mut context, stored, d.c1);
    let term = d.eq(&mut context, first, second);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[]),
        d.arr(d.elt0(), &[]),
        true,
    ));
}

#[test]
fn arrays_with_equal_rows_and_different_defaults_are_unequal() {
    let (mut context, d) = build_fixture();
    // Both arrays carry the same kept row c0 -> e1, but their defaults differ (elt0 vs elt2).
    let term = d.eq(&mut context, d.a, d.b);
    false_assertion_0(d.eval(
        &context,
        &[term],
        &[],
        d.arr(d.elt0(), &[(d.idx0(), d.elt1())]),
        d.arr(ui(d.element_sort, 2), &[(d.idx0(), d.elt1())]),
        true,
    ));
}
