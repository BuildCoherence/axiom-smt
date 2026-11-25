use super::*;
use crate::engine::array::{test_support, ArrayRoles};
#[cfg(not(feature = "certify"))]
use crate::engine::encode::solve;
#[cfg(feature = "certify")]
use crate::engine::encode::solve_checked;
use crate::engine::encode::{EngineAnswer, EngineStats};
use crate::query::{Assumption, CaptureInputs, CheckLimits, LiveSignature, SessionConfig};
use crate::term::Context;
use std::sync::{Arc, RwLock};

pub(super) fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(super) fn snapshot(context: &Context, roots: &[Term]) -> QuerySnapshot {
    let stats = context.storage_stats();
    let (owner, generation, _) = context.bool_sort().identity_key();
    let signature = LiveSignature {
        arrays: Vec::new(),
        sorts: (1..stats.live_sorts)
            .map(|i| Sort::from_identity_key((owner, generation, i as u32)))
            .collect(),
        declarations: (0..stats.live_declarations)
            .map(|i| context.declaration_at(i as u32))
            .collect(),
        definitions: Vec::new(),
        #[cfg(feature = "proofs")]
        sort_aliases: Default::default(),
    };
    capture(context, roots, signature)
}

pub(super) fn capture(
    context: &Context,
    roots: &[Term],
    signature: LiveSignature,
) -> QuerySnapshot {
    QuerySnapshot::capture_with_ir(
        context,
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumptions: roots
                .iter()
                .map(|&term| Assumption {
                    term,
                    atom: term,
                    negated: false,
                })
                .collect(),
            assumption_sources: vec![None; roots.len()],
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature,
        },
        Arc::new(RwLock::new(
            crate::engine::ir::IrArena::try_new(context.bool_sort()).unwrap(),
        )),
    )
    .unwrap()
}

pub(super) fn solve_model(snapshot: &QuerySnapshot) -> Option<FiniteModel> {
    let control = control();
    #[cfg(not(feature = "certify"))]
    let answer = solve(snapshot, &control, &mut EngineStats::default());
    #[cfg(feature = "certify")]
    let answer = solve_checked(snapshot, &control, &mut EngineStats::default())
        .0
        .without_certificate()
        .expect("checking engine accepted the reduced query");
    let mut candidate = match answer {
        EngineAnswer::Sat(candidate) => candidate,
        EngineAnswer::Unsat(_) => return None,
        _ => panic!("engine did not decide small problem"),
    };
    candidate.reconstruct(snapshot).unwrap();
    let (values, artifacts) = candidate.into_parts();
    artifacts.validate_for(snapshot).unwrap();
    let completed = crate::model::complete_term_values(snapshot, &values, &control).unwrap();
    let certified = match crate::certify::qf_uf::check_qf_uf(snapshot, completed, &control).unwrap()
    {
        crate::certify::qf_uf::Certification::Certified(candidate) => candidate,
        _ => panic!("model did not certify"),
    };
    Some(FiniteModel::from_certified(snapshot.clone(), certified, &control).unwrap())
}

pub(super) struct World {
    pub(super) context: Context,
    pub(super) roles: ArrayRoles,
    pub(super) a: Term,
    pub(super) b: Term,
    pub(super) i: Term,
    pub(super) j: Term,
    pub(super) e: Term,
    pub(super) f: Term,
}

impl World {
    pub(super) fn new() -> Self {
        let mut context = Context::new();
        let array = context.fresh_sort("A").unwrap();
        let index = context.fresh_sort("I").unwrap();
        let element = context.fresh_sort("E").unwrap();
        let roles = test_support::roles(&mut context, array, index, element);
        let a = test_support::constant(&mut context, "a", array);
        let b = test_support::constant(&mut context, "b", array);
        let i = test_support::constant(&mut context, "i", index);
        let j = test_support::constant(&mut context, "j", index);
        let e = test_support::constant(&mut context, "e", element);
        let f = test_support::constant(&mut context, "f", element);
        Self {
            context,
            roles,
            a,
            b,
            i,
            j,
            e,
            f,
        }
    }
    pub(super) fn select(&mut self, a: Term, i: Term) -> Term {
        self.context.apply(self.roles.select, &[a, i]).unwrap()
    }
    pub(super) fn store(&mut self, a: Term, i: Term, e: Term) -> Term {
        self.context.apply(self.roles.store, &[a, i, e]).unwrap()
    }
    pub(super) fn eq(&mut self, a: Term, b: Term) -> Term {
        self.context.equal(a, b).unwrap()
    }
    pub(super) fn ne(&mut self, a: Term, b: Term) -> Term {
        self.context.distinct(&[a, b]).unwrap()
    }
    pub(super) fn shape(&self, roots: &[Term]) -> AdmittedShape {
        test_support::check(&self.context, roots, &[self.roles]).unwrap()
    }
}

pub(super) fn lifted(
    context: &Context,
    roles: &[ArrayRoles],
    shape: &AdmittedShape,
    original: &QuerySnapshot,
    check: &QuerySnapshot,
    model: &FiniteModel,
    witnesses: &[(Sort, &[Term])],
) -> LiftedModel {
    lift(
        &LiftInput {
            context,
            roles,
            shape,
            original,
            check,
            witnesses,
        },
        model,
        &LiftBudget::default(),
        &control(),
    )
    .unwrap()
}

pub(super) fn default(model: &FiniteModel, roles: ArrayRoles) -> ModelValue {
    model
        .interpretations()
        .iter()
        .find(|f| f.declaration() == roles.select)
        .unwrap()
        .default()
}

pub(super) fn rows(output: &LiftedModel, value: ModelValue) -> &[(ModelValue, ModelValue)] {
    &output
        .arrays
        .iter()
        .find(|s| s.sort == value.sort() && s.arrays.iter().any(|a| a.value == value))
        .unwrap()
        .arrays
        .iter()
        .find(|a| a.value == value)
        .unwrap()
        .rows
}

pub(super) fn expected(
    model: &FiniteModel,
    roles: ArrayRoles,
    cells: &[(Term, Term)],
) -> Vec<(ModelValue, ModelValue)> {
    let mut result: Vec<_> = cells
        .iter()
        .map(|&(i, e)| (model.value(i).unwrap(), model.value(e).unwrap()))
        .filter(|&(_, e)| e != default(model, roles))
        .collect();
    let domain = model.domain(roles.index).unwrap();
    result.sort_by_key(|&(i, _)| domain.iter().position(|&v| v == i).unwrap());
    result.dedup();
    result
}

#[derive(Clone, Debug)]
pub(super) struct TotalArray {
    pub(super) default: ModelValue,
    pub(super) rows: Vec<(ModelValue, ModelValue)>,
}

impl TotalArray {
    pub(super) fn read(&self, index: ModelValue) -> ModelValue {
        self.rows
            .iter()
            .find(|&&(i, _)| i == index)
            .map_or(self.default, |&(_, e)| e)
    }

    fn store(mut self, index: ModelValue, element: ModelValue) -> Self {
        self.rows.retain(|&(i, _)| i != index);
        if element != self.default {
            self.rows.push((index, element));
        }
        self
    }
}

impl PartialEq for TotalArray {
    fn eq(&self, other: &Self) -> bool {
        self.default == other.default
            && self
                .rows
                .iter()
                .chain(&other.rows)
                .all(|&(i, _)| self.read(i) == other.read(i))
    }
}

impl Eq for TotalArray {}

pub(super) fn array_from(output: &LiftedModel, value: ModelValue) -> TotalArray {
    let sort = output
        .arrays
        .iter()
        .find(|s| s.sort == value.sort())
        .unwrap();
    let array = sort.arrays.iter().find(|a| a.value == value).unwrap();
    TotalArray {
        default: sort.default,
        rows: array.rows.clone(),
    }
}

#[derive(Debug, Eq, PartialEq)]
enum Value {
    Scalar(ModelValue),
    Array(TotalArray),
    Bool(bool),
}

fn evaluate(
    context: &Context,
    roles: super::super::ArrayRoles,
    output: &LiftedModel,
    term: Term,
) -> Value {
    let view = context.term(term).unwrap();
    let args: Vec<_> = view.arguments().collect();
    match view.operator {
        Operator::Apply(d) if args.is_empty() => {
            let value = output
                .constants
                .iter()
                .find(|&&(decl, _)| decl == d)
                .unwrap()
                .1;
            if value.sort() == roles.array {
                Value::Array(array_from(output, value))
            } else {
                Value::Scalar(value)
            }
        }
        Operator::Apply(d) if d == roles.select => {
            let Value::Array(array) = evaluate(context, roles, output, args[0]) else {
                panic!("nonarray select")
            };
            let Value::Scalar(index) = evaluate(context, roles, output, args[1]) else {
                panic!("nonscalar index")
            };
            Value::Scalar(array.read(index))
        }
        Operator::Apply(d) if d == roles.store => {
            let Value::Array(array) = evaluate(context, roles, output, args[0]) else {
                panic!("nonarray store")
            };
            let Value::Scalar(index) = evaluate(context, roles, output, args[1]) else {
                panic!("nonscalar index")
            };
            let Value::Scalar(element) = evaluate(context, roles, output, args[2]) else {
                panic!("nonscalar element")
            };
            Value::Array(array.store(index, element))
        }
        Operator::Equal | Operator::Distinct => {
            let values: Vec<_> = args
                .iter()
                .map(|&t| evaluate(context, roles, output, t))
                .collect();
            Value::Bool(if view.operator == Operator::Equal {
                values.windows(2).all(|pair| pair[0] == pair[1])
            } else {
                values
                    .iter()
                    .enumerate()
                    .all(|(i, value)| values[i + 1..].iter().all(|other| value != other))
            })
        }
        Operator::And => Value::Bool(
            args.iter()
                .all(|&t| evaluate(context, roles, output, t) == Value::Bool(true)),
        ),
        Operator::Not => {
            Value::Bool(evaluate(context, roles, output, args[0]) == Value::Bool(false))
        }
        _ => panic!("unexpected original operator"),
    }
}

fn hand_instances(w: &mut World, shape: &AdmittedShape) -> (Vec<Term>, Vec<Term>) {
    if shape.arrays.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut witnesses = Vec::new();
    let mut lemmas = Vec::new();
    for (position, pair) in shape.arrays[0].pairs.iter().enumerate() {
        let witness =
            test_support::constant(&mut w.context, &format!("w{position}"), w.roles.index);
        witnesses.push(witness);
        let left = w.select(pair.left, witness);
        let right = w.select(pair.right, witness);
        let equal = w.eq(pair.left, pair.right);
        let different = w.ne(left, right);
        lemmas.push(w.context.or(&[equal, different]).unwrap());
    }
    let named: Vec<_> = shape.indices[0]
        .terms
        .iter()
        .copied()
        .chain(witnesses.iter().copied())
        .collect();
    for store in &shape.arrays[0].stores {
        for &index in &named {
            let read = w.select(store.term, index);
            let base = w.select(store.array, index);
            let same = w.eq(store.index, index);
            let at = w.eq(read, store.element);
            lemmas.push(w.context.implies(same, at).unwrap());
            let different = w.ne(store.index, index);
            let away = w.eq(read, base);
            lemmas.push(w.context.implies(different, away).unwrap());
        }
    }
    (lemmas, witnesses)
}

fn literals(w: &mut World) -> Vec<Term> {
    let stored_i = w.store(w.a, w.i, w.e);
    let stored_j = w.store(w.a, w.j, w.f);
    let stored_twice = w.store(stored_i, w.j, w.f);
    let ai = w.select(w.a, w.i);
    let bj = w.select(w.b, w.j);
    let store_read = w.select(stored_i, w.j);
    vec![
        w.eq(w.a, w.b),
        w.ne(w.a, w.b),
        w.eq(w.b, stored_i),
        w.ne(w.b, stored_i),
        w.eq(stored_i, stored_j),
        w.ne(stored_i, stored_j),
        w.eq(w.b, stored_twice),
        w.eq(ai, w.e),
        w.ne(ai, w.e),
        w.eq(bj, w.f),
        w.ne(bj, w.f),
        w.eq(store_read, w.f),
        w.eq(w.i, w.j),
        w.ne(w.i, w.j),
        w.eq(w.e, w.f),
        w.ne(w.e, w.f),
    ]
}

fn self_check(real_reduction: bool) {
    let mut sat = 0usize;
    let mut evaluated = 0usize;
    let mut problems = 0usize;
    for count in 1..=3 {
        let mut choices = Vec::new();
        for first in 0..16 {
            if count == 1 {
                choices.push(vec![first]);
                continue;
            }
            for second in first + 1..16 {
                if count == 2 {
                    choices.push(vec![first, second]);
                    continue;
                }
                for third in second + 1..16 {
                    choices.push(vec![first, second, third]);
                }
            }
        }
        for choice in choices {
            let mut w = World::new();
            let literals = literals(&mut w);
            let originals: Vec<_> = choice.iter().map(|&i| literals[i]).collect();
            let conjunction = if originals.len() == 1 {
                originals[0]
            } else {
                w.context.and(&originals).unwrap()
            };
            let shape = w.shape(&[conjunction]);
            let original = snapshot(&w.context, &[conjunction]);
            let (lemmas, witnesses) = if real_reduction {
                let reduction = crate::engine::array::reduce::reduce(
                    &mut w.context,
                    &shape,
                    &crate::engine::array::ArrayBudget::default(),
                    &control(),
                )
                .unwrap();
                (
                    reduction
                        .lemmas
                        .into_iter()
                        .map(|lemma| lemma.term)
                        .collect(),
                    reduction
                        .witnesses
                        .into_iter()
                        .map(|witness| witness.term)
                        .collect(),
                )
            } else {
                hand_instances(&mut w, &shape)
            };
            let reduced: Vec<_> = originals.iter().copied().chain(lemmas).collect();
            let check = snapshot(&w.context, &reduced);
            problems += 1;
            let Some(model) = solve_model(&check) else {
                continue;
            };
            let output = lifted(
                &w.context,
                &[w.roles],
                &shape,
                &original,
                &check,
                &model,
                &[(w.roles.index, &witnesses)],
            );
            sat += 1;
            for &assertion in &originals {
                assert_eq!(
                    evaluate(&w.context, w.roles, &output, assertion),
                    Value::Bool(true),
                    "literal choices {choice:?}, assertion {assertion:?}"
                );
                evaluated += 1;
            }
            assert_eq!(
                evaluate(&w.context, w.roles, &output, conjunction),
                Value::Bool(true)
            );
        }
    }
    assert_eq!(problems, 696);
    assert!(sat > 0);
    println!("self-check real_reduction={real_reduction} problems={problems} sat={sat} originals={evaluated} false=0");
}

#[test]
fn generated_models_satisfy_every_original_with_plain_witness_slices() {
    self_check(false);
}

#[test]
fn real_reduction_models_satisfy_every_original() {
    self_check(true);
}

#[test]
fn independent_evaluator_detects_corrupted_read_and_per_array_defaults() {
    let mut w = World::new();
    let stored = w.store(w.a, w.i, w.e);
    let original_root = w.eq(w.b, stored);
    let shape = w.shape(&[original_root]);
    let original = snapshot(&w.context, &[original_root]);
    let ai = w.select(w.a, w.i);
    let bi = w.select(w.b, w.i);
    let roots = [original_root, w.eq(ai, w.f), w.eq(bi, w.e), w.ne(w.e, w.f)];
    let check = snapshot(&w.context, &roots);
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
        evaluate(&w.context, w.roles, &output, original_root),
        Value::Bool(true)
    );
    let a = array_from(&output, model.value(w.a).unwrap());
    let b = array_from(&output, model.value(w.b).unwrap());
    assert_eq!(
        a.clone()
            .store(model.value(w.i).unwrap(), model.value(w.e).unwrap()),
        b
    );
    let mut wrong = b.clone();
    wrong.default = model.value(w.f).unwrap();
    if wrong.default == b.default {
        wrong.default = model.value(w.e).unwrap();
    }
    assert_ne!(
        a.store(model.value(w.i).unwrap(), model.value(w.e).unwrap()),
        wrong
    );
    let mut wrong = output.clone();
    let b = wrong.arrays[0]
        .arrays
        .iter_mut()
        .find(|a| a.value == model.value(w.b).unwrap())
        .unwrap();
    b.rows = vec![(model.value(w.i).unwrap(), model.value(w.f).unwrap())];
    assert_eq!(
        evaluate(&w.context, w.roles, &wrong, original_root),
        Value::Bool(false)
    );
}

#[test]
fn unnamed_table_cells_cannot_break_original_store_equality() {
    let mut w = World::new();
    let stored = w.store(w.a, w.i, w.e);
    let original_root = w.eq(w.b, stored);
    let shape = w.shape(&[original_root]);
    let original = snapshot(&w.context, &[original_root]);
    let stored_read = w.select(stored, w.i);
    let ai = w.select(w.a, w.i);
    let aj = w.select(w.a, w.j);
    let bj = w.select(w.b, w.j);
    let roots = [
        original_root,
        w.eq(stored_read, w.e),
        w.eq(ai, w.f),
        w.eq(aj, w.f),
        w.eq(bj, w.e),
        w.ne(w.i, w.j),
        w.ne(w.e, w.f),
    ];
    let check = snapshot(&w.context, &roots);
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
            default: model.value(w.e).unwrap(),
            arrays: vec![
                ArrayRows {
                    value: model.value(w.a).unwrap(),
                    rows: vec![(model.value(w.i).unwrap(), model.value(w.f).unwrap())]
                },
                ArrayRows {
                    value: model.value(w.b).unwrap(),
                    rows: vec![]
                }
            ],
            unconstrained: vec![]
        }]
    );
    assert_eq!(
        evaluate(&w.context, w.roles, &output, original_root),
        Value::Bool(true)
    );
    assert_eq!(
        array_from(&output, model.value(w.a).unwrap()).read(model.value(w.j).unwrap()),
        default(&model, w.roles)
    );
}
