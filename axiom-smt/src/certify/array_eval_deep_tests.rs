//! Deep cases and the self-check against an independently written table lookup.

use std::path::Path;

use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits};
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::super::candidate::ExactValue;
use super::{
    ArrayEvaluator, ArrayModel, ArrayRole, ArrayRow, ArrayValue, Bound, EvalValue,
    EvaluationBudget, Incomplete, ModelEntry, ScalarValue, Verdict,
};

fn ui(sort: Sort, ordinal: u32) -> ScalarValue {
    ScalarValue::Uninterpreted(ExactValue::Uninterpreted { sort, ordinal })
}

fn declare_const(context: &mut Context, name: &str, sort: Sort) -> Term {
    let declaration = context.declare(name, &[], sort).unwrap();
    context.apply(declaration, &[]).unwrap()
}
/// The store chain is walked on the heap, so a ten-thousand-deep term fits a 256 KiB stack.
#[test]
fn a_store_chain_ten_thousand_deep_is_walked_on_a_small_stack() {
    let join = std::thread::Builder::new()
        .name("array-eval-deep-store".into())
        .stack_size(256 * 1024)
        .spawn(|| -> Result<(), String> {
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
            let e0 = declare_const(&mut context, "e0", element_sort);
            let e1 = declare_const(&mut context, "e1", element_sort);
            let mut current = a;
            for _ in 0..9999 {
                current = context.apply(store, &[current, c0, e0]).unwrap();
            }
            current = context.apply(store, &[current, c0, e1]).unwrap();
            let selected = context.apply(select, &[current, c0]).unwrap();
            let term = context.construct(Operator::Equal, &[selected, e1]).unwrap();
            let model = ArrayModel::new(vec![
                ModelEntry {
                    constant: a,
                    value: EvalValue::Array(ArrayValue::from_sample(ui(element_sort, 0), &[])),
                },
                ModelEntry {
                    constant: c0,
                    value: EvalValue::Scalar(ui(index_sort, 0)),
                },
                ModelEntry {
                    constant: e0,
                    value: EvalValue::Scalar(ui(element_sort, 0)),
                },
                ModelEntry {
                    constant: e1,
                    value: EvalValue::Scalar(ui(element_sort, 1)),
                },
            ]);
            let role = ArrayRole {
                array_sort,
                index_sort,
                element_sort,
                select,
                store,
                const_array: None,
            };
            let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![role]), model);
            match evaluator.evaluate(
                &[term],
                &[],
                EvaluationBudget::default(),
                &CheckControl::new(&CheckLimits::default()),
            ) {
                Verdict::Valid => Ok(()),
                other => Err(format!("expected the later store to win, got {other:?}")),
            }
        })
        .expect("spawn the small-stack thread");
    join.join()
        .expect("a ten-thousand-deep chain must not overflow the call stack")
        .expect("the later store at depth ten thousand wins");
}

/// A shared subterm is evaluated once: a forty-level shared `And` has 2^41 tree-form nodes but
/// only forty-one distinct terms, so a small node budget still decides it.
#[test]
fn a_shared_term_with_2_pow_41_tree_form_fits_a_small_node_budget() {
    let mut context = Context::new();
    let bool_sort = context.bool_sort();
    let p = declare_const(&mut context, "p", bool_sort);
    let mut current = p;
    for _ in 0..40 {
        current = context
            .construct(Operator::And, &[current, current])
            .unwrap();
    }
    let term = context.construct(Operator::Equal, &[current, p]).unwrap();
    let model = ArrayModel::new(vec![ModelEntry {
        constant: p,
        value: EvalValue::Scalar(ScalarValue::Boolean(true)),
    }]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget { nodes: 50 },
        &CheckControl::new(&CheckLimits::default()),
    );
    assert_eq!(verdict, Verdict::Valid);
}

/// Exhausting the node bound reports `Incomplete` naming the bound, with nothing half-decided.
#[test]
fn an_exhausted_node_bound_reports_incomplete_with_nothing_partial() {
    let mut context = Context::new();
    let bool_sort = context.bool_sort();
    let p = declare_const(&mut context, "p", bool_sort);
    let q = declare_const(&mut context, "q", bool_sort);
    let term = context.construct(Operator::And, &[p, q]).unwrap();
    let model = ArrayModel::new(vec![
        ModelEntry {
            constant: p,
            value: EvalValue::Scalar(ScalarValue::Boolean(true)),
        },
        ModelEntry {
            constant: q,
            value: EvalValue::Scalar(ScalarValue::Boolean(true)),
        },
    ]);
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![]), model);
    let verdict = evaluator.evaluate(
        &[term],
        &[],
        EvaluationBudget { nodes: 1 },
        &CheckControl::new(&CheckLimits::default()),
    );
    match verdict {
        Verdict::Incomplete(Incomplete { bound, .. }) => assert_eq!(bound, Bound::Nodes),
        other => panic!("expected Incomplete, got {other:?}"),
    }
}

/// A control already stopped gives `Stopped`, never a budget exhaustion.
#[test]
fn a_control_already_stopped_gives_stopped_never_a_budget() {
    let mut context = Context::new();
    let bool_sort = context.bool_sort();
    let p = declare_const(&mut context, "p", bool_sort);
    let q = declare_const(&mut context, "q", bool_sort);
    let term = context.construct(Operator::And, &[p, q]).unwrap();
    let model = ArrayModel::new(vec![
        ModelEntry {
            constant: p,
            value: EvalValue::Scalar(ScalarValue::Boolean(true)),
        },
        ModelEntry {
            constant: q,
            value: EvalValue::Scalar(ScalarValue::Boolean(true)),
        },
    ]);
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    let evaluator = ArrayEvaluator::new(&context, super::RoleTable::new(vec![]), model);
    let verdict = evaluator.evaluate(&[term], &[], EvaluationBudget::default(), &control);
    assert_eq!(verdict, Verdict::Stopped(StopReason::Cancelled));
}

// ---- The self-check against an independently written table lookup. ----

/// A dumb array: a default element and, over the finite sample, at most one row per index value.
#[derive(Clone, Copy, Debug)]
struct DumbArray {
    default: u8,
    at0: Option<u8>,
    at1: Option<u8>,
}

impl DumbArray {
    fn lookup(&self, index: u8) -> u8 {
        match index {
            0 => self.at0.unwrap_or(self.default),
            1 => self.at1.unwrap_or(self.default),
            _ => self.default,
        }
    }

    fn store(&self, index: u8, element: u8) -> DumbArray {
        let mut next = *self;
        match index {
            0 => next.at0 = Some(element),
            1 => next.at1 = Some(element),
            _ => {}
        }
        next
    }
}

#[derive(Clone, Copy, Debug)]
enum Dumb {
    Array(DumbArray),
    Scalar(u8),
}

fn all_array_values() -> Vec<DumbArray> {
    let mut values = Vec::new();
    for default in [0u8, 1] {
        values.push(DumbArray {
            default,
            at0: None,
            at1: None,
        });
        for element in [0u8, 1] {
            values.push(DumbArray {
                default,
                at0: Some(element),
                at1: None,
            });
        }
        for element in [0u8, 1] {
            values.push(DumbArray {
                default,
                at0: None,
                at1: Some(element),
            });
        }
        for element0 in [0u8, 1] {
            for element1 in [0u8, 1] {
                values.push(DumbArray {
                    default,
                    at0: Some(element0),
                    at1: Some(element1),
                });
            }
        }
    }
    values
}

fn to_array_value(value: &DumbArray, sort: Sort) -> ArrayValue {
    let mut rows = Vec::new();
    if let Some(element) = value.at0 {
        rows.push(ArrayRow {
            index: ui(sort, 0),
            element: ui(sort, u32::from(element)),
        });
    }
    if let Some(element) = value.at1 {
        rows.push(ArrayRow {
            index: ui(sort, 1),
            element: ui(sort, u32::from(element)),
        });
    }
    ArrayValue::from_sample(ui(sort, u32::from(value.default)), &rows)
}

struct DumbEnv<'a> {
    context: &'a Context,
    va: &'a DumbArray,
    vb: &'a DumbArray,
    a: Declaration,
    b: Declaration,
    select: Declaration,
    store: Declaration,
    c0: Term,
    c1: Term,
}

impl DumbEnv<'_> {
    fn value(&self, term: Term) -> Dumb {
        let index_of = |argument: Term| -> u8 {
            if argument == self.c0 {
                0
            } else if argument == self.c1 {
                1
            } else {
                panic!("every select and store index is c0 or c1")
            }
        };
        let view = self
            .context
            .term(term)
            .expect("every enumerated term is local");
        let Operator::Apply(declaration) = view.operator else {
            panic!("every enumerated term is an application")
        };
        if declaration == self.a {
            Dumb::Array(*self.va)
        } else if declaration == self.b {
            Dumb::Array(*self.vb)
        } else if declaration == self.select {
            let Dumb::Array(array) = self.value(view.argument(0)) else {
                panic!("select over a non-array")
            };
            Dumb::Scalar(array.lookup(index_of(view.argument(1))))
        } else if declaration == self.store {
            let Dumb::Array(array) = self.value(view.argument(0)) else {
                panic!("store over a non-array")
            };
            Dumb::Array(array.store(index_of(view.argument(1)), index_of(view.argument(2))))
        } else {
            panic!("an enumerated term names an unknown declaration")
        }
    }
}

/// Over two index values and two element values, every array value with at most two rows, and
/// every term of depth at most two built from two array constants with `select` and `store`: the
/// kernel's value of each term equals a dumb table lookup, pointwise and by default.
#[test]
fn the_kernel_agrees_with_an_independent_table_lookup() {
    let mut context = Context::new();
    let sort = context.fresh_sort("S").unwrap();
    let array_sort = context.fresh_sort("A").unwrap();
    let select = context
        .declare("select", &[array_sort, sort], sort)
        .unwrap();
    let store = context
        .declare("store", &[array_sort, sort, sort], array_sort)
        .unwrap();
    let a_decl = context.declare("a", &[], array_sort).unwrap();
    let b_decl = context.declare("b", &[], array_sort).unwrap();
    let c0 = declare_const(&mut context, "c0", sort);
    let c1 = declare_const(&mut context, "c1", sort);
    let c2 = declare_const(&mut context, "c2", sort);
    let a = context.apply(a_decl, &[]).unwrap();
    let b = context.apply(b_decl, &[]).unwrap();

    // Every term of depth at most two built from a, b, select and store.
    let mut terms: Vec<Term> = vec![a, b];
    let mut depth1: Vec<Term> = Vec::new();
    for base in [a, b] {
        for index in [c0, c1] {
            depth1.push(context.apply(select, &[base, index]).unwrap());
        }
        for index in [c0, c1] {
            for element in [c0, c1] {
                depth1.push(context.apply(store, &[base, index, element]).unwrap());
            }
        }
    }
    terms.extend(depth1.clone());
    let depth1_arrays: Vec<Term> = depth1
        .iter()
        .filter(|term| context.term(**term).unwrap().sort == array_sort)
        .copied()
        .collect();
    for base in depth1_arrays {
        for index in [c0, c1] {
            terms.push(context.apply(select, &[base, index]).unwrap());
        }
        for index in [c0, c1] {
            for element in [c0, c1] {
                terms.push(context.apply(store, &[base, index, element]).unwrap());
            }
        }
    }

    let values = all_array_values();
    let control = CheckControl::new(&CheckLimits::default());
    let const_for = |ordinal: u8| -> Term {
        if ordinal == 0 {
            c0
        } else {
            c1
        }
    };
    let mut cases = 0usize;
    for value_a in &values {
        for value_b in &values {
            // Phase 1: build every equality term and read the dumb value; no evaluator is live,
            // so the context may still be mutated.
            let mut checks: Vec<(Term, bool)> = Vec::new();
            for term in &terms {
                let env = DumbEnv {
                    context: &context,
                    va: value_a,
                    vb: value_b,
                    a: a_decl,
                    b: b_decl,
                    select,
                    store,
                    c0,
                    c1,
                };
                let expected = env.value(*term);
                if context.term(*term).unwrap().sort == array_sort {
                    let Dumb::Array(array) = expected else {
                        panic!("an array-sorted term must be an array")
                    };
                    for (index, probe) in [(0, c0), (1, c1), (2, c2)] {
                        let value = array.lookup(index);
                        let selected = context.apply(select, &[*term, probe]).unwrap();
                        let good = context
                            .construct(Operator::Equal, &[selected, const_for(value)])
                            .unwrap();
                        let bad = context
                            .construct(Operator::Equal, &[selected, const_for(1 - value)])
                            .unwrap();
                        checks.push((good, true));
                        checks.push((bad, false));
                        cases += 2;
                    }
                } else {
                    let Dumb::Scalar(expected) = expected else {
                        panic!("a non-array term must be a scalar")
                    };
                    let good = context
                        .construct(Operator::Equal, &[*term, const_for(expected)])
                        .unwrap();
                    let bad = context
                        .construct(Operator::Equal, &[*term, const_for(1 - expected)])
                        .unwrap();
                    checks.push((good, true));
                    checks.push((bad, false));
                    cases += 2;
                }
            }
            // Phase 2: the model borrows the context only here, after the context is no longer
            // mutated, so the evaluator may hold the context across its whole loop.
            let model = ArrayModel::new(vec![
                ModelEntry {
                    constant: a,
                    value: EvalValue::Array(to_array_value(value_a, sort)),
                },
                ModelEntry {
                    constant: b,
                    value: EvalValue::Array(to_array_value(value_b, sort)),
                },
                ModelEntry {
                    constant: c0,
                    value: EvalValue::Scalar(ui(sort, 0)),
                },
                ModelEntry {
                    constant: c1,
                    value: EvalValue::Scalar(ui(sort, 1)),
                },
                ModelEntry {
                    constant: c2,
                    value: EvalValue::Scalar(ui(sort, 2)),
                },
            ]);
            let evaluator = ArrayEvaluator::new(
                &context,
                super::RoleTable::new(vec![ArrayRole {
                    array_sort,
                    index_sort: sort,
                    element_sort: sort,
                    select,
                    store,
                    const_array: None,
                }]),
                model,
            );
            for (term, expect_valid) in &checks {
                let expected = if *expect_valid {
                    Verdict::Valid
                } else {
                    Verdict::FalseAssertion { position: 0 }
                };
                assert_eq!(
                    evaluator.evaluate(&[*term], &[], EvaluationBudget::default(), &control),
                    expected,
                );
            }
        }
    }
    // 18 x 18 assignments; 42 array terms probed at 3 indices and 20 scalar terms, each checked
    // both ways.
    assert_eq!(cases, (42 * 3 + 20) * 2 * 18 * 18);
    assert_eq!(terms.len(), 62);
}

/// The two reference solvers agree with the kernel on a seeded sample of the
/// synthetic evaluation cases, written as scripts by the model-check tool. The
/// sample's rule and seed are pinned in the fixture's README.
#[test]
fn the_reference_solvers_agree_with_the_kernel_on_a_seeded_sample() {
    let mut context = Context::new();
    let sort = context.fresh_sort("S").unwrap();
    let array_sort = context.fresh_sort("A").unwrap();
    let select = context
        .declare("select", &[array_sort, sort], sort)
        .unwrap();
    let store = context
        .declare("store", &[array_sort, sort, sort], array_sort)
        .unwrap();
    let a_decl = context.declare("a", &[], array_sort).unwrap();
    let b_decl = context.declare("b", &[], array_sort).unwrap();
    let c0 = declare_const(&mut context, "c0", sort);
    let c1 = declare_const(&mut context, "c1", sort);
    let c2 = declare_const(&mut context, "c2", sort);
    let a = context.apply(a_decl, &[]).unwrap();
    let b = context.apply(b_decl, &[]).unwrap();
    let index_const = [c0, c1, c2];
    let const_for = |ordinal: u8| -> Term {
        if ordinal == 0 {
            c0
        } else {
            c1
        }
    };

    // Every term of depth at most two built from a, b, select and store, in the
    // kernel/lookup test's order.
    let mut terms: Vec<Term> = vec![a, b];
    let mut depth1: Vec<Term> = Vec::new();
    for base in [a, b] {
        for index in [c0, c1] {
            depth1.push(context.apply(select, &[base, index]).unwrap());
        }
        for index in [c0, c1] {
            for element in [c0, c1] {
                depth1.push(context.apply(store, &[base, index, element]).unwrap());
            }
        }
    }
    terms.extend(depth1.clone());
    let depth1_arrays: Vec<Term> = depth1
        .iter()
        .filter(|term| context.term(**term).unwrap().sort == array_sort)
        .copied()
        .collect();
    for base in depth1_arrays {
        for index in [c0, c1] {
            terms.push(context.apply(select, &[base, index]).unwrap());
        }
        for index in [c0, c1] {
            for element in [c0, c1] {
                terms.push(context.apply(store, &[base, index, element]).unwrap());
            }
        }
    }
    assert_eq!(terms.len(), 62);
    let values = all_array_values();
    assert_eq!(values.len(), 18);

    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/array/synthetic_check.tsv");
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    let limits = CheckLimits::default();
    let mut checked = 0usize;
    for line in text
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("id\t"))
    {
        let mut columns = line.split('\t');
        let _id = columns.next().unwrap();
        let kind = columns.next().unwrap();
        let detail = columns.next().unwrap();
        let cvc5 = columns.next().unwrap();
        let z3 = columns.next().unwrap();
        assert_eq!(kind, "synthetic");
        let fields: Vec<&str> = detail.split_whitespace().collect();
        assert_eq!(fields.len(), 6, "detail: {detail}");
        let va_index: usize = fields[0].trim_start_matches("va").parse().unwrap();
        let vb_index: usize = fields[1].trim_start_matches("vb").parse().unwrap();
        let term_index: usize = fields[2].trim_start_matches('t').parse().unwrap();
        let is_array = fields[3] == "arr";
        let probe: i8 = fields[4].trim_start_matches('p').parse().unwrap();
        let good: u8 = fields[5].trim_start_matches('g').parse().unwrap();
        assert!((good == 0 || good == 1), "detail: {detail}");
        let va = values[va_index];
        let vb = values[vb_index];
        let term = terms[term_index];
        let env = DumbEnv {
            context: &context,
            va: &va,
            vb: &vb,
            a: a_decl,
            b: b_decl,
            select,
            store,
            c0,
            c1,
        };
        let expected = env.value(term);
        let (value, lhs) = if is_array {
            let Dumb::Array(array) = expected else {
                panic!("an array-sorted term must be an array: {detail}")
            };
            assert!((probe == 0 || probe == 1 || probe == 2), "detail: {detail}");
            let selected = context
                .apply(select, &[term, index_const[probe as usize]])
                .unwrap();
            (array.lookup(probe as u8), selected)
        } else {
            assert_eq!(probe, -1, "detail: {detail}");
            let Dumb::Scalar(scalar) = expected else {
                panic!("a non-array term must be a scalar: {detail}")
            };
            (scalar, term)
        };
        let probe_const = const_for(if good == 1 { value } else { 1 - value });
        let assertion = context
            .construct(Operator::Equal, &[lhs, probe_const])
            .unwrap();
        let model = ArrayModel::new(vec![
            ModelEntry {
                constant: a,
                value: EvalValue::Array(to_array_value(&va, sort)),
            },
            ModelEntry {
                constant: b,
                value: EvalValue::Array(to_array_value(&vb, sort)),
            },
            ModelEntry {
                constant: c0,
                value: EvalValue::Scalar(ui(sort, 0)),
            },
            ModelEntry {
                constant: c1,
                value: EvalValue::Scalar(ui(sort, 1)),
            },
            ModelEntry {
                constant: c2,
                value: EvalValue::Scalar(ui(sort, 2)),
            },
        ]);
        let evaluator = ArrayEvaluator::new(
            &context,
            super::RoleTable::new(vec![ArrayRole {
                array_sort,
                index_sort: sort,
                element_sort: sort,
                select,
                store,
                const_array: None,
            }]),
            model,
        );
        let verdict = evaluator.evaluate(
            &[assertion],
            &[],
            EvaluationBudget::default(),
            &CheckControl::new(&limits),
        );
        let expected = match verdict {
            Verdict::Valid => "sat",
            Verdict::FalseAssertion { .. } => "unsat",
            other => panic!("the kernel did not decide {detail}: {other:?}"),
        };
        assert_eq!(
            expected,
            if good == 1 { "sat" } else { "unsat" },
            "detail: {detail}"
        );
        assert_eq!(cvc5, expected, "detail: {detail}");
        assert_eq!(z3, expected, "detail: {detail}");
        checked += 1;
    }
    assert!(checked >= 2000, "sampled only {checked}");
}
