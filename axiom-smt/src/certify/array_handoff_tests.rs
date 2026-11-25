//! The finalizer seam of the independent array evaluator: the bead's named cases, the
//! pass-through of the evaluator's own outcomes, the state a veto leaves behind, and the
//! publication gate on the accepted handle.

use crate::certify::array_eval::{
    ArrayEvaluator, ArrayModel, ArrayRole, ArrayRow, ArrayValue, Bound, EvalValue,
    EvaluationBudget, ModelEntry, Refusal, RoleTable, ScalarValue, Verdict,
};
use crate::certify::candidate::ExactValue;
use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits};
use crate::session::CheckStatus;
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::{ArrayCertification, ArrayPublicationRefusal, CertifiedArrayCandidate, FalseOriginal};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn declare_const(context: &mut Context, name: &str, sort: Sort) -> Term {
    let declaration = context.declare(name, &[], sort).unwrap();
    context.apply(declaration, &[]).unwrap()
}

/// The declared sorts, symbols and constants of the standard fixture. It is `Copy` so a test
/// can build terms against the context and then evaluate them without holding either borrow at
/// once.
#[derive(Clone, Copy)]
struct Decls {
    index_sort: Sort,
    element_sort: Sort,
    array_sort: Sort,
    select: Declaration,
    store: Declaration,
    a: Term,
    c0: Term,
    c1: Term,
    e0: Term,
    e1: Term,
}

impl Decls {
    fn select(&self, context: &mut Context, array: Term, index: Term) -> Term {
        context.apply(self.select, &[array, index]).unwrap()
    }

    fn store(&self, context: &mut Context, array: Term, index: Term, element: Term) -> Term {
        context.apply(self.store, &[array, index, element]).unwrap()
    }

    fn eq(&self, context: &mut Context, left: Term, right: Term) -> Term {
        context.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn distinct(&self, context: &mut Context, arguments: &[Term]) -> Term {
        context.construct(Operator::Distinct, arguments).unwrap()
    }

    fn ui(&self, sort: Sort, ordinal: u32) -> ScalarValue {
        ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal })
    }

    fn arr(&self, default: ScalarValue, rows: &[(ScalarValue, ScalarValue)]) -> EvalValue {
        let rows = rows
            .iter()
            .map(|&(index, element)| ArrayRow { index, element })
            .collect::<Vec<_>>();
        EvalValue::Array(ArrayValue::from_sample(default, &rows))
    }

    fn role(&self) -> ArrayRole {
        ArrayRole {
            array_sort: self.array_sort,
            index_sort: self.index_sort,
            element_sort: self.element_sort,
            select: self.select,
            store: self.store,
            const_array: None,
        }
    }

    /// The candidate model: the value of every constant the fixture names. `a` is left out
    /// entirely when `None`: the model then has no value for the array constant.
    fn entries(&self, a: Option<EvalValue>, c0_index: u32, c1_index: u32) -> Vec<ModelEntry> {
        let mut entries = Vec::new();
        if let Some(value) = a {
            entries.push(ModelEntry {
                constant: self.a,
                value,
            });
        }
        entries.push(ModelEntry {
            constant: self.c0,
            value: EvalValue::Scalar(self.ui(self.index_sort, c0_index)),
        });
        entries.push(ModelEntry {
            constant: self.c1,
            value: EvalValue::Scalar(self.ui(self.index_sort, c1_index)),
        });
        entries.push(ModelEntry {
            constant: self.e0,
            value: EvalValue::Scalar(self.ui(self.element_sort, 0)),
        });
        entries.push(ModelEntry {
            constant: self.e1,
            value: EvalValue::Scalar(self.ui(self.element_sort, 1)),
        });
        entries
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
    let a = declare_const(&mut context, "a", array_sort);
    let c0 = declare_const(&mut context, "c0", index_sort);
    let c1 = declare_const(&mut context, "c1", index_sort);
    let e0 = declare_const(&mut context, "e0", element_sort);
    let e1 = declare_const(&mut context, "e1", element_sort);
    (
        context,
        Decls {
            index_sort,
            element_sort,
            array_sort,
            select,
            store,
            a,
            c0,
            c1,
            e0,
            e1,
        },
    )
}

/// Two array sorts over one index sort and one shared element sort.
#[derive(Clone, Copy)]
struct TwoSortDecls {
    index_sort: Sort,
    element_sort: Sort,
    array_sort_1: Sort,
    array_sort_2: Sort,
    select_1: Declaration,
    store_1: Declaration,
    select_2: Declaration,
    store_2: Declaration,
    a1: Term,
    a2: Term,
    c0: Term,
    e0: Term,
    e1: Term,
}

impl TwoSortDecls {
    fn select_1(&self, context: &mut Context, array: Term, index: Term) -> Term {
        context.apply(self.select_1, &[array, index]).unwrap()
    }

    fn select_2(&self, context: &mut Context, array: Term, index: Term) -> Term {
        context.apply(self.select_2, &[array, index]).unwrap()
    }

    fn eq(&self, context: &mut Context, left: Term, right: Term) -> Term {
        context.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn ui(&self, sort: Sort, ordinal: u32) -> ScalarValue {
        ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal })
    }

    fn roles(&self) -> Vec<ArrayRole> {
        vec![
            ArrayRole {
                array_sort: self.array_sort_1,
                index_sort: self.index_sort,
                element_sort: self.element_sort,
                select: self.select_1,
                store: self.store_1,
                const_array: None,
            },
            ArrayRole {
                array_sort: self.array_sort_2,
                index_sort: self.index_sort,
                element_sort: self.element_sort,
                select: self.select_2,
                store: self.store_2,
                const_array: None,
            },
        ]
    }

    fn entries(&self) -> Vec<ModelEntry> {
        let element_0 = self.ui(self.element_sort, 0);
        let element_1 = self.ui(self.element_sort, 1);
        vec![
            ModelEntry {
                constant: self.a1,
                value: EvalValue::Array(ArrayValue::from_sample(
                    element_0,
                    &[ArrayRow {
                        index: self.ui(self.index_sort, 0),
                        element: element_1,
                    }],
                )),
            },
            ModelEntry {
                constant: self.a2,
                value: EvalValue::Array(ArrayValue::from_sample(element_0, &[])),
            },
            ModelEntry {
                constant: self.c0,
                value: EvalValue::Scalar(self.ui(self.index_sort, 0)),
            },
            ModelEntry {
                constant: self.e0,
                value: EvalValue::Scalar(element_0),
            },
            ModelEntry {
                constant: self.e1,
                value: EvalValue::Scalar(element_1),
            },
        ]
    }
}

fn build_two_sort_fixture() -> (Context, TwoSortDecls) {
    let mut context = Context::new();
    let index_sort = context.fresh_sort("I").unwrap();
    let element_sort = context.fresh_sort("E").unwrap();
    let array_sort_1 = context.fresh_sort("A1").unwrap();
    let array_sort_2 = context.fresh_sort("A2").unwrap();
    let select_1 = context
        .declare("select1", &[array_sort_1, index_sort], element_sort)
        .unwrap();
    let store_1 = context
        .declare(
            "store1",
            &[array_sort_1, index_sort, element_sort],
            array_sort_1,
        )
        .unwrap();
    let select_2 = context
        .declare("select2", &[array_sort_2, index_sort], element_sort)
        .unwrap();
    let store_2 = context
        .declare(
            "store2",
            &[array_sort_2, index_sort, element_sort],
            array_sort_2,
        )
        .unwrap();
    let a1 = declare_const(&mut context, "a1", array_sort_1);
    let a2 = declare_const(&mut context, "a2", array_sort_2);
    let c0 = declare_const(&mut context, "c0", index_sort);
    let e0 = declare_const(&mut context, "e0", element_sort);
    let e1 = declare_const(&mut context, "e1", element_sort);
    (
        context,
        TwoSortDecls {
            index_sort,
            element_sort,
            array_sort_1,
            array_sort_2,
            select_1,
            store_1,
            select_2,
            store_2,
            a1,
            a2,
            c0,
            e0,
            e1,
        },
    )
}

#[derive(Default)]
struct AnswerSink {
    values: Vec<CheckStatus>,
}

impl AnswerSink {
    fn prepare(
        entries: &[ModelEntry],
        handle: &CertifiedArrayCandidate,
    ) -> Result<CheckStatus, ArrayPublicationRefusal> {
        handle.authorize(entries)?;
        Ok(CheckStatus::Sat)
    }
}

#[derive(Default)]
struct ModelSink {
    truths: Vec<Vec<bool>>,
}

impl ModelSink {
    /// The truth of each probe in the model the handle was certified on: the published content
    /// of the model artifact, read by the evaluator itself.
    fn prepare(
        context: &Context,
        role: ArrayRole,
        handle: &CertifiedArrayCandidate,
        probes: &[Term],
    ) -> Result<Vec<bool>, ArrayPublicationRefusal> {
        let model = ArrayModel::new(handle.entries().to_vec());
        let evaluator = ArrayEvaluator::new(context, RoleTable::new(vec![role]), model);
        Ok(probes
            .iter()
            .map(|probe| {
                let slice = std::slice::from_ref(probe);
                matches!(
                    evaluator.evaluate(slice, &[], EvaluationBudget::default(), &control()),
                    Verdict::Valid
                )
            })
            .collect())
    }
}

struct MockFinalizer<'a> {
    context: &'a Context,
    assertions: &'a [Term],
    assumptions: &'a [Term],
    role: ArrayRole,
    probes: Vec<Term>,
    answer: AnswerSink,
    model: ModelSink,
}

#[derive(Debug)]
enum MockFailure {
    Publication(ArrayPublicationRefusal),
    VetoedOriginal(FalseOriginal),
}

impl<'a> MockFinalizer<'a> {
    fn new(
        context: &'a Context,
        assertions: &'a [Term],
        assumptions: &'a [Term],
        role: ArrayRole,
        probes: Vec<Term>,
    ) -> Self {
        Self {
            context,
            assertions,
            assumptions,
            role,
            probes,
            answer: AnswerSink::default(),
            model: ModelSink::default(),
        }
    }

    /// Runs one check: publishes only what the seam accepts, and reports the veto as a
    /// failure; nothing of a vetoed candidate is handed to either sink.
    fn complete(
        &mut self,
        entries: Vec<ModelEntry>,
        budget: EvaluationBudget,
        control: &CheckControl,
    ) -> Result<ArrayCertification, MockFailure> {
        let certification = super::certify_array(
            self.context,
            self.assertions,
            self.assumptions,
            RoleTable::new(vec![self.role]),
            entries,
            budget,
            control,
        );
        match certification {
            ArrayCertification::Accepted(handle) => {
                self.publish(handle.entries(), &handle)?;
                Ok(ArrayCertification::Accepted(handle))
            }
            ArrayCertification::Veto { obligation } => Err(MockFailure::VetoedOriginal(obligation)),
            other => Ok(other),
        }
    }

    fn publish(
        &mut self,
        entries: &[ModelEntry],
        handle: &CertifiedArrayCandidate,
    ) -> Result<(), MockFailure> {
        let answer = AnswerSink::prepare(entries, handle).map_err(MockFailure::Publication)?;
        let truths = ModelSink::prepare(self.context, self.role, handle, &self.probes)
            .map_err(MockFailure::Publication)?;
        self.answer.values.push(answer);
        self.model.truths.push(truths);
        Ok(())
    }

    fn empty(&self) -> bool {
        self.answer.values.is_empty() && self.model.truths.is_empty()
    }
}

#[test]
fn two_stores_in_the_wrong_order_at_one_index_are_a_veto() {
    let (mut context, d) = build_fixture();
    let inner = d.store(&mut context, d.a, d.c0, d.e0);
    let outer = d.store(&mut context, inner, d.c0, d.e1);
    let selected = d.select(&mut context, outer, d.c0);
    // The assertion claims the result of the earlier store winning at one index.
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Veto { obligation } = certification else {
        panic!("the wrong store order vetoes: {certification:?}");
    };
    assert_eq!(
        obligation,
        FalseOriginal::Assertion {
            position: 0,
            term: assertion
        }
    );
}

#[test]
fn a_model_without_the_array_constant_is_refused_not_vetoed() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    // The model names no value for the array constant: its default is missing, and a constant
    // with no value is a refusal, never a truth value.
    let entries = d.entries(None, 0, 1);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    match certification {
        ArrayCertification::Refused(refusal) => {
            assert_eq!(refusal, Refusal::MissingConstantValue(d.a))
        }
        other => panic!("a missing constant is refused before any verdict: {other:?}"),
    }
}

#[test]
fn conflicting_rows_in_a_candidate_are_refused_not_accepted_or_vetoed() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let index_0 = d.ui(d.index_sort, 0);
    // Two rows that give one index different elements: no function, and a guess either way.
    let value = d.arr(
        d.ui(d.element_sort, 1),
        &[
            (index_0, d.ui(d.element_sort, 0)),
            (index_0, d.ui(d.element_sort, 1)),
        ],
    );
    let entries = d.entries(Some(value), 0, 1);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    match certification {
        ArrayCertification::Refused(refusal) => {
            assert_eq!(refusal, Refusal::ConflictingRows(d.a))
        }
        other => panic!("conflicting rows are refused, never accepted and never a veto: {other:?}"),
    }
}

#[test]
fn one_value_for_two_index_constants_vetoes_their_distinctness() {
    let (mut context, d) = build_fixture();
    let assertion = d.distinct(&mut context, &[d.c0, d.c1]);
    // The model gives both index constants one value.
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 0);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Veto { obligation } = certification else {
        panic!("the alias vetoes the distinctness: {certification:?}");
    };
    assert_eq!(
        obligation,
        FalseOriginal::Assertion {
            position: 0,
            term: assertion
        }
    );
}

#[test]
fn the_alias_makes_a_read_over_write_instance_false() {
    let (mut context, d) = build_fixture();
    let stored = d.store(&mut context, d.a, d.c0, d.e1);
    let read_after = d.select(&mut context, stored, d.c1);
    let read_before = d.select(&mut context, d.a, d.c1);
    // The read-over-write instance for a different index.
    let assertion = d.eq(&mut context, read_after, read_before);
    // The model aliases the write index and the read index to one value.
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 0);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Veto { obligation } = certification else {
        panic!("the alias vetoes the read-over-write instance: {certification:?}");
    };
    assert_eq!(
        obligation,
        FalseOriginal::Assertion {
            position: 0,
            term: assertion
        }
    );
}

#[test]
fn a_valid_plain_case_is_accepted_with_every_assertion_true() {
    let (mut context, d) = build_fixture();
    let selected0 = d.select(&mut context, d.a, d.c0);
    let first = d.eq(&mut context, selected0, d.e1);
    let selected1 = d.select(&mut context, d.a, d.c1);
    let second = d.eq(&mut context, selected1, d.e0);
    // The model reads e1 at c0 and the default e0 at c1: both assertions hold.
    let value = d.arr(
        d.ui(d.element_sort, 0),
        &[(d.ui(d.index_sort, 0), d.ui(d.element_sort, 1))],
    );
    let entries = d.entries(Some(value), 0, 1);
    let assertions = [first, second];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Accepted(handle) = certification else {
        panic!("every assertion is true: {certification:?}");
    };
    assert!(handle.authorize(handle.entries()).is_ok());
}

#[test]
fn a_valid_case_with_two_array_sorts_over_a_shared_element_sort_is_accepted() {
    let (mut context, d) = build_two_sort_fixture();
    let selected1 = d.select_1(&mut context, d.a1, d.c0);
    let first = d.eq(&mut context, selected1, d.e1);
    let selected2 = d.select_2(&mut context, d.a2, d.c0);
    let second = d.eq(&mut context, selected2, d.e0);
    let entries = d.entries();
    let assertions = [first, second];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(d.roles()),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Accepted(handle) = certification else {
        panic!("both assertions hold in the two-sort model: {certification:?}");
    };
    assert!(handle.authorize(handle.entries()).is_ok());
}

#[test]
fn a_false_assumption_vetoes_and_the_corrected_check_is_accepted() {
    let (mut context, d) = build_fixture();
    let selected0 = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected0, d.e1);
    let selected1 = d.select(&mut context, d.a, d.c1);
    let second_assumption = d.eq(&mut context, selected1, d.e1);
    let probes = vec![assertion, second_assumption];
    // The vetoed model reads the default at c1: the second assumption is false.
    let row_c0 = (d.ui(d.index_sort, 0), d.ui(d.element_sort, 1));
    let vetoed = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[row_c0])), 0, 1);
    // The corrected model reads e1 at c1: every original is true.
    let corrected = d.entries(
        Some(d.arr(
            d.ui(d.element_sort, 0),
            &[row_c0, (d.ui(d.index_sort, 1), d.ui(d.element_sort, 1))],
        )),
        0,
        1,
    );
    let assertions = [assertion];
    let assumptions = [assertion, second_assumption];
    let mut finalizer = MockFinalizer::new(&context, &assertions, &assumptions, d.role(), probes);
    assert!(finalizer.empty());
    let Err(MockFailure::VetoedOriginal(obligation)) =
        finalizer.complete(vetoed, EvaluationBudget::default(), &control())
    else {
        panic!("the false assumption vetoes");
    };
    assert_eq!(
        obligation,
        FalseOriginal::Assumption {
            position: 1,
            term: second_assumption
        }
    );
    // The veto left the finalizer as it was before the check.
    assert!(finalizer.empty());
    // The corrected next check on the same captured originals succeeds and publishes exactly
    // the corrected model: nothing of the vetoed attempt is visible in the result.
    let ArrayCertification::Accepted(handle) = finalizer
        .complete(corrected, EvaluationBudget::default(), &control())
        .unwrap()
    else {
        panic!("the corrected model satisfies every original");
    };
    assert!(handle.authorize(handle.entries()).is_ok());
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.truths, [[true, true]]);
}

#[test]
fn a_false_later_assertion_is_the_named_veto() {
    let (mut context, d) = build_fixture();
    let selected0 = d.select(&mut context, d.a, d.c0);
    let first = d.eq(&mut context, selected0, d.e1);
    let selected1 = d.select(&mut context, d.a, d.c1);
    let second = d.eq(&mut context, selected1, d.e1);
    // The model reads e1 at c0 and the default at c1: the first holds, the second does not.
    let value = d.arr(
        d.ui(d.element_sort, 0),
        &[(d.ui(d.index_sort, 0), d.ui(d.element_sort, 1))],
    );
    let entries = d.entries(Some(value), 0, 1);
    let assertions = [first, second];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    let ArrayCertification::Veto { obligation } = certification else {
        panic!("the false second assertion vetoes: {certification:?}");
    };
    assert_eq!(
        obligation,
        FalseOriginal::Assertion {
            position: 1,
            term: assertions[1]
        }
    );
}

#[test]
fn a_veto_carries_no_model_artifact_and_leaves_no_state() {
    let (mut context, d) = build_fixture();
    let inner = d.store(&mut context, d.a, d.c0, d.e0);
    let outer = d.store(&mut context, inner, d.c0, d.e1);
    let selected = d.select(&mut context, outer, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    );
    // The veto names its single field; there is no model to take from it.
    match certification {
        ArrayCertification::Veto { obligation } => {
            assert_eq!(
                obligation,
                FalseOriginal::Assertion {
                    position: 0,
                    term: assertion
                }
            );
        }
        other => panic!("a false original vetoes: {other:?}"),
    }
    let probe_selected = d.select(&mut context, d.a, d.c0);
    let probe = d.eq(&mut context, probe_selected, d.e0);
    let probes = vec![probe];
    let mut finalizer = MockFinalizer::new(&context, &assertions, &[], d.role(), probes);
    assert!(finalizer.empty());
    let Err(MockFailure::VetoedOriginal(_)) = finalizer.complete(
        d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1),
        EvaluationBudget::default(),
        &control(),
    ) else {
        panic!("the false original vetoes");
    };
    // Nothing was handed to either sink: the state is as it was before the check.
    assert!(finalizer.empty());
}

#[test]
fn a_stop_is_passed_through_unchanged() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &stopped,
    );
    let ArrayCertification::Stopped(reason) = certification else {
        panic!("a stopped check is passed through: {certification:?}");
    };
    assert_eq!(reason, StopReason::Cancelled);
}

#[test]
fn an_incomplete_evaluation_is_passed_through_unchanged() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let assertions = [assertion];
    let certification = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget { nodes: 1 },
        &control(),
    );
    let ArrayCertification::Incomplete(incomplete) = certification else {
        panic!("an exhausted budget is passed through: {certification:?}");
    };
    assert_eq!(incomplete.bound, Bound::Nodes);
    assert_eq!(incomplete.operation, d.c0);
}

#[test]
fn publishing_a_model_the_handle_was_not_certified_on_is_refused() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let other = d.entries(Some(d.arr(d.ui(d.element_sort, 1), &[])), 0, 1);
    let assertions = [assertion];
    let ArrayCertification::Accepted(handle) = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    ) else {
        panic!("the model satisfies the assertion");
    };
    assert_eq!(
        handle.authorize(&other),
        Err(ArrayPublicationRefusal::WrongModel)
    );
    let probes = vec![assertion];
    let mut finalizer = MockFinalizer::new(&context, &assertions, &[], d.role(), probes);
    match finalizer.publish(&other, &handle) {
        Err(MockFailure::Publication(refusal)) => {
            assert_eq!(refusal, ArrayPublicationRefusal::WrongModel)
        }
        other => {
            panic!("publishing a model the handle was not certified on is refused: {other:?}")
        }
    }
    assert!(finalizer.empty());
    assert!(finalizer.publish(handle.entries(), &handle).is_ok());
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.truths, [[true]]);
}

#[test]
fn a_part_of_the_certified_model_is_not_the_certified_model() {
    let (mut context, d) = build_fixture();
    let selected = d.select(&mut context, d.a, d.c0);
    let assertion = d.eq(&mut context, selected, d.e0);
    let entries = d.entries(Some(d.arr(d.ui(d.element_sort, 0), &[])), 0, 1);
    let assertions = [assertion];
    let ArrayCertification::Accepted(handle) = super::certify_array(
        &context,
        &assertions,
        &[],
        RoleTable::new(vec![d.role()]),
        entries,
        EvaluationBudget::default(),
        &control(),
    ) else {
        panic!("the model satisfies the assertion");
    };
    let whole = handle.entries();
    assert!(whole.len() > 1);
    assert_eq!(handle.authorize(whole), Ok(()));
    // Every proper part: the prefixes share the artifact's address.
    for end in 0..whole.len() {
        assert_eq!(
            handle.authorize(&whole[..end]),
            Err(ArrayPublicationRefusal::WrongModel),
            "the prefix of length {end}"
        );
    }
    for start in 1..=whole.len() {
        assert_eq!(
            handle.authorize(&whole[start..]),
            Err(ArrayPublicationRefusal::WrongModel),
            "the suffix from {start}"
        );
    }
}
