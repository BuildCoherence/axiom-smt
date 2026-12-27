use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::certify::quantified::QuantifiedRefutation;
use crate::certify::{AcceptedFinal, UnsatEvidenceLevel};
use crate::check_control::CheckControl;
use crate::engine::encode::{self, EngineAnswer, EngineStats};
use crate::engine::quantified::{
    check_refutation_with_support, LoopBudget, LoopOutcome, QuantifiedSolve,
};
use crate::query::{Logic, QuerySnapshot, SessionConfig};
use crate::session::{AssertionId, Session};
use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
use crate::term::{Declaration, Operator, Sort, Term};

use super::binding::Binding;
use super::erase::{AbstractOperator, Erased};
use super::{poll, Result};

const PROBE_WORK: usize = 1 << 24;

#[cfg(all(test, feature = "certify"))]
thread_local! {
    static TEST_LOOP_BUDGET: std::cell::Cell<Option<LoopBudget>> = const { std::cell::Cell::new(None) };
}

#[cfg(all(test, feature = "certify"))]
pub(crate) fn with_test_loop_budget<T>(budget: LoopBudget, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<LoopBudget>);

    impl Drop for Restore {
        fn drop(&mut self) {
            TEST_LOOP_BUDGET.with(|current| current.set(self.0));
        }
    }

    let _restore = Restore(TEST_LOOP_BUDGET.with(|current| current.replace(Some(budget))));
    run()
}

enum Evidence {
    Ground(AcceptedFinal),
    Quantified(QuantifiedRefutation),
}

pub(super) struct Refutation {
    pub(super) binding: Binding,
    pub(super) support: Option<Vec<usize>>,
    // The session keeps the captured scope alive.
    _session: Session,
    snapshot: QuerySnapshot,
    evidence: Evidence,
}

impl Refutation {
    pub(super) fn current(
        &self,
        source: &Rc<super::source::Snapshot>,
        owner: &Rc<()>,
        revision: u64,
        control: &CheckControl,
    ) -> bool {
        self.binding.current(source, owner, revision)
            && control.poll().is_ok()
            && match &self.evidence {
                Evidence::Ground(receipt) => {
                    receipt.matches(&self.snapshot, UnsatEvidenceLevel::Full)
                }
                Evidence::Quantified(receipt) => receipt.refutes(&self.snapshot),
            }
    }
}

pub(super) fn refute(binding: Binding, control: &CheckControl) -> Result<Option<Refutation>> {
    refute_with_support(binding, control, false)
}

pub(super) fn probe(
    binding: Binding,
    control: &CheckControl,
    collect_support: bool,
) -> Result<Option<Refutation>> {
    let bounded = control.within_work(PROBE_WORK);
    let result = (|| {
        let mut applications = false;
        for term in &binding.erased().source.terms {
            poll(&bounded)?;
            if matches!(term.operator, super::source::Operator::Declared(_))
                && !term.arguments.is_empty()
            {
                applications = true;
                break;
            }
        }
        if !applications {
            return Ok(None);
        }
        refute_with_policy(binding, &bounded, collect_support, true)
    })();
    control
        .propagate_stop(&bounded)
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    poll(control)?;
    result
}

pub(super) fn refute_with_support(
    binding: Binding,
    control: &CheckControl,
    collect_support: bool,
) -> Result<Option<Refutation>> {
    refute_with_policy(binding, control, collect_support, false)
}

fn refute_with_policy(
    binding: Binding,
    control: &CheckControl,
    collect_support: bool,
    observed_candidates: bool,
) -> Result<Option<Refutation>> {
    let augmented = with_array_axioms(binding.erased(), control)?;
    let problem = augmented.as_ref().unwrap_or_else(|| binding.erased());
    let (session, snapshot, sorts, functions) = lower(problem, control)?;
    check_target(problem, &snapshot, &sorts, &functions, control)?;
    let mut support = None;
    let evidence = if snapshot.is_quantified() {
        let budget = LoopBudget::default();
        #[cfg(all(test, feature = "certify"))]
        let budget = TEST_LOOP_BUDGET.with(|current| current.get().unwrap_or(budget));
        let mut solve = match QuantifiedSolve::new_controlled(&snapshot, budget, control) {
            Ok(solve) => solve,
            Err(_) => return Ok(None),
        };
        if observed_candidates {
            solve.prefer_observed_candidates();
        }
        if !binding.erased().source.constructors.is_empty() {
            if let Some(heads) = constructor_heads(binding.erased(), &functions, control) {
                solve.prefer_constructor_triggers(heads);
            }
        }
        #[cfg(all(test, feature = "certify"))]
        let mut solve = ObservedSolve {
            solve: &mut solve,
            record: !observed_candidates,
        };
        if solve.search(control).is_err() {
            return Ok(None);
        }
        let Ok(steps) = solve.steps_with(control) else {
            return Ok(None);
        };
        let (outcome, hint) =
            check_refutation_with_support(&snapshot, steps, control, collect_support);
        match outcome {
            LoopOutcome::Unsat(receipt) if receipt.refutes(&snapshot) => {
                support = support_positions(&snapshot, hint, control).filter(|positions| {
                    positions
                        .iter()
                        .all(|&position| position < binding.erased().assertions.len())
                });
                Evidence::Quantified(receipt)
            }
            _ => return Ok(None),
        }
    } else {
        let (answer, checker) =
            encode::solve_fully_checked(&snapshot, control, &mut EngineStats::default());
        if !matches!(answer, EngineAnswer::Unsat(_))
            || !checker.certifies(&snapshot, UnsatEvidenceLevel::Full)
        {
            return Ok(None);
        }
        let receipt = checker.accepted_final().ok_or("missing Full UF receipt")?;
        Evidence::Ground(receipt)
    };
    poll(control)?;
    Ok(Some(Refutation {
        binding,
        support,
        _session: session,
        snapshot,
        evidence,
    }))
}

fn constructor_heads(
    erased: &Erased,
    functions: &[Declaration],
    control: &CheckControl,
) -> Option<Vec<Declaration>> {
    control.poll().ok()?;
    let mut heads = Vec::new();
    for (key, &head) in erased.functions.iter().zip(functions) {
        control.poll().ok()?;
        if let super::source::Operator::Declared(id) = &key.operator {
            if erased.source.constructors.contains(id) && !key.signature.arguments.is_empty() {
                heads.try_reserve(1).ok()?;
                heads.push(head);
            }
        }
    }
    Some(heads)
}

fn support_positions(
    snapshot: &QuerySnapshot,
    support: Option<Vec<AssertionId>>,
    control: &CheckControl,
) -> Option<Vec<usize>> {
    let mut remaining = HashSet::new();
    for id in support? {
        control.poll().ok()?;
        if !remaining.insert(id) {
            return None;
        }
    }
    let mut positions = Vec::new();
    for (position, assertion) in snapshot.assertions().iter().enumerate() {
        control.poll().ok()?;
        if remaining.remove(&assertion.id) {
            positions.push(position);
        }
    }
    remaining.is_empty().then_some(positions)
}

#[cfg(all(test, feature = "certify"))]
mod support_tests {
    use super::*;
    use crate::query::CancellationToken;
    use crate::reader::{FormReader, ReadOutcome};
    use crate::script_route::ScriptDriver;

    #[test]
    fn constructor_trigger_heads_exclude_constants_selectors_and_ordinary_functions() {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut driver = super::super::Driver::new("UFDT").unwrap();
        let mut reader = FormReader::new("constructor heads");
        reader
            .feed(
                b"(declare-datatype N ((z)(s (p N))))
            (declare-fun f (N) N)(declare-const a N)
            (assert (= (s a) (f (p a))))(assert (= z (p z)))",
            )
            .unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            driver.command(form, &control).unwrap();
        }
        let prepared = driver.prepare(&control).unwrap();
        let erased = prepared.binding.erased();
        let (_session, _snapshot, _, functions) = lower(erased, &control).unwrap();
        let original = &erased.source;
        let root = &original.terms[original.assertions[0].root];
        let constructor = &original.terms[root.arguments[0]].operator;
        let at = erased
            .functions
            .iter()
            .position(|key| &key.operator == constructor)
            .unwrap();
        assert_eq!(
            constructor_heads(erased, &functions, &control),
            Some(vec![functions[at]])
        );
        let failed = crate::engine::sat::tests::refusing_allocations_from(1, || {
            constructor_heads(erased, &functions, &control)
        });
        assert_eq!(failed, None);
        let token = CancellationToken::new();
        token.cancel();
        let stopped = CheckControl::new(&crate::query::CheckLimits {
            timeout: None,
            cancellation: Some(token),
        });
        assert_eq!(constructor_heads(erased, &functions, &stopped), None);
    }

    fn snapshot(assertions: usize) -> (Session, QuerySnapshot) {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        let mut driver = super::super::Driver::new("UFDT").unwrap();
        let mut reader = FormReader::new("support positions");
        reader
            .feed("(assert true)".repeat(assertions).as_bytes())
            .unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            driver.command(form, &control).unwrap();
        }
        let prepared = driver.prepare(&control).unwrap();
        let (session, snapshot, _, _) = lower(prepared.binding.erased(), &control).unwrap();
        (session, snapshot)
    }

    #[test]
    fn support_positions_use_the_bound_roster_and_reject_unusable_hints() {
        let (_session, snapshot) = snapshot(3);
        let ids = snapshot
            .assertions()
            .iter()
            .map(|assertion| assertion.id)
            .collect::<Vec<_>>();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            support_positions(&snapshot, Some(vec![ids[2], ids[0]]), &control),
            Some(vec![0, 2])
        );
        assert_eq!(
            support_positions(&snapshot, Some(vec![ids[0], ids[0]]), &control),
            None
        );
        assert_eq!(support_positions(&snapshot, None, &control), None);
        assert_eq!(
            support_positions(&snapshot, Some(vec![]), &control),
            Some(vec![])
        );
        let (_other, outside) = self::snapshot(4);
        assert_eq!(
            support_positions(&snapshot, Some(vec![outside.assertions()[3].id]), &control),
            None
        );
        let token = CancellationToken::new();
        let stopped = CheckControl::new(&crate::query::CheckLimits {
            timeout: None,
            cancellation: Some(token.clone()),
        });
        token.cancel();
        assert_eq!(
            support_positions(&snapshot, Some(vec![ids[0]]), &stopped),
            None
        );
        assert_eq!(support_positions(&snapshot, Some(vec![]), &stopped), None);
    }
}

#[cfg(all(test, feature = "certify"))]
#[derive(Debug)]
pub(crate) struct TestLoopObservation {
    pub(crate) rounds: usize,
    pub(crate) lemmas: usize,
    pub(crate) result: String,
}

#[cfg(all(test, feature = "certify"))]
thread_local! {
    static TEST_LOOP_OBSERVATIONS: std::cell::RefCell<Option<Vec<TestLoopObservation>>> = const { std::cell::RefCell::new(None) };
}

#[cfg(all(test, feature = "certify"))]
pub(crate) fn observe_test_loop<T>(run: impl FnOnce() -> T) -> (T, Vec<TestLoopObservation>) {
    struct Restore(Option<Vec<TestLoopObservation>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TEST_LOOP_OBSERVATIONS.with(|current| {
                current.replace(self.0.take());
            });
        }
    }
    let _restore =
        Restore(TEST_LOOP_OBSERVATIONS.with(|current| current.replace(Some(Vec::new()))));
    let result = run();
    let observations = TEST_LOOP_OBSERVATIONS.with(|current| current.replace(None).unwrap());
    (result, observations)
}

#[cfg(all(test, feature = "certify"))]
struct ObservedSolve<'a, 's> {
    solve: &'a mut QuantifiedSolve<'s>,
    record: bool,
}

#[cfg(all(test, feature = "certify"))]
impl<'s> std::ops::Deref for ObservedSolve<'_, 's> {
    type Target = QuantifiedSolve<'s>;
    fn deref(&self) -> &Self::Target {
        self.solve
    }
}

#[cfg(all(test, feature = "certify"))]
impl ObservedSolve<'_, '_> {
    fn search(&mut self, control: &CheckControl) -> std::result::Result<(), LoopOutcome> {
        let result = self.solve.search(control);
        if self.record {
            TEST_LOOP_OBSERVATIONS.with(|current| {
                if let Some(observations) = current.borrow_mut().as_mut() {
                    observations.push(TestLoopObservation {
                        rounds: self.solve.rounds(),
                        lemmas: self.solve.lowering().lemmas().len(),
                        result: format!("{result:?}"),
                    });
                }
            });
        }
        result
    }
}

fn error(error: impl std::fmt::Debug) -> String {
    format!("UF abstraction: {error:?}")
}

fn core(name: &str) -> Result<Operator> {
    Ok(match name {
        "=" => Operator::Equal,
        "distinct" => Operator::Distinct,
        "and" => Operator::And,
        "or" => Operator::Or,
        "not" => Operator::Not,
        "xor" => Operator::Xor,
        "=>" => Operator::Implies,
        "ite" => Operator::Ite,
        _ => return Err("unknown Boolean abstraction operator".into()),
    })
}

/// Appends the read-over-write axioms for every array shape that has both a `select`
/// and a `store` function, so the erased uninterpreted-function problem carries the
/// array theory laws the erasure dropped. The axioms are theorems of the array theory,
/// so unsat of the augmented problem implies unsat of the original; they are added only
/// for already-quantified problems, leaving the ground path untouched. `check_target`
/// verifies the lowered snapshot against these synthetic terms exactly as it does for
/// the original assertions, so a refutation using an axiom is still checked against
/// the axiom's lowered form.
fn with_array_axioms(erased: &Erased, control: &CheckControl) -> Result<Option<Erased>> {
    poll(control)?;
    if !erased
        .terms
        .iter()
        .any(|term| matches!(term.operator, AbstractOperator::Quantifier(true, _)))
    {
        // Ground or exists-only problems: the quantified refutation route is
        // not the deciding path, and axioms would only add quantified work.
        return Ok(None);
    }
    let mut shapes: Vec<(usize, usize, usize)> = Vec::new();
    for (array_id, sort) in erased.sorts.iter().enumerate() {
        if let super::source::Sort::Array(index, elem) = sort {
            let (Some(index_id), Some(elem_id)) = (
                erased
                    .sorts
                    .iter()
                    .position(|candidate| *candidate == **index),
                erased
                    .sorts
                    .iter()
                    .position(|candidate| *candidate == **elem),
            ) else {
                continue;
            };
            if !shapes.contains(&(array_id, index_id, elem_id)) {
                shapes.push((array_id, index_id, elem_id));
            }
        }
    }
    if shapes.is_empty() {
        return Ok(None);
    }
    let mut next_binder = 0usize;
    for term in &erased.terms {
        match &term.operator {
            AbstractOperator::Bound(id) => next_binder = next_binder.max(*id + 1),
            AbstractOperator::Quantifier(_, binders) => {
                for (id, _) in binders {
                    next_binder = next_binder.max(*id + 1);
                }
            }
            _ => {}
        }
    }
    let mut augmented = erased.clone();
    let mut ordinal = 0usize;
    for (array_id, index_id, elem_id) in shapes {
        poll(control)?;
        let array_sort = erased.sorts[array_id].clone();
        let index_sort = erased.sorts[index_id].clone();
        let elem_sort = erased.sorts[elem_id].clone();
        let select = erased.functions.iter().position(|key| {
            matches!(&key.operator, super::source::Operator::Theory(name, indices) if indices.is_empty() && name == "select")
                && key.signature.arguments == vec![array_sort.clone(), index_sort.clone()]
                && key.signature.result == elem_sort
        });
        let store = erased.functions.iter().position(|key| {
            matches!(&key.operator, super::source::Operator::Theory(name, indices) if indices.is_empty() && name == "store")
                && key.signature.arguments
                    == vec![array_sort.clone(), index_sort.clone(), elem_sort.clone()]
                && key.signature.result == array_sort
        });
        let (Some(select), Some(store)) = (select, store) else {
            continue;
        };
        let push_bound = |erased: &mut Erased, id: usize, sort: usize| -> usize {
            erased.terms.push(super::erase::AbstractTerm {
                operator: AbstractOperator::Bound(id),
                arguments: Vec::new(),
                sort,
            });
            erased.terms.len() - 1
        };
        let push_function =
            |erased: &mut Erased, function: usize, args: &[usize], sort: usize| -> usize {
                erased.terms.push(super::erase::AbstractTerm {
                    operator: AbstractOperator::Function(function),
                    arguments: args.to_vec(),
                    sort,
                });
                erased.terms.len() - 1
            };
        let push_core = |erased: &mut Erased, name: &str, args: &[usize]| -> usize {
            erased.terms.push(super::erase::AbstractTerm {
                operator: AbstractOperator::Core(name.to_owned()),
                arguments: args.to_vec(),
                sort: 0,
            });
            erased.terms.len() - 1
        };
        let push_forall = |erased: &mut Erased, binders: &[(usize, usize)], body: usize| -> usize {
            erased.terms.push(super::erase::AbstractTerm {
                operator: AbstractOperator::Quantifier(true, binders.to_vec()),
                arguments: vec![body],
                sort: 0,
            });
            erased.terms.len() - 1
        };
        // forall a i v. select(store(a, i, v), i) = v
        let a = next_binder;
        next_binder += 1;
        let i = next_binder;
        next_binder += 1;
        let v = next_binder;
        next_binder += 1;

        let ba = push_bound(&mut augmented, a, array_id);
        let bi = push_bound(&mut augmented, i, index_id);
        let bv = push_bound(&mut augmented, v, elem_id);
        let stored = push_function(&mut augmented, store, &[ba, bi, bv], array_id);

        let read = push_function(&mut augmented, select, &[stored, bi], elem_id);
        let eq = push_core(&mut augmented, "=", &[read, bv]);
        let root = push_forall(
            &mut augmented,
            &[(a, array_id), (i, index_id), (v, elem_id)],
            eq,
        );
        augmented.assertions.push(super::source::Assertion {
            occurrence: (usize::MAX, ordinal),
            name: None,
            root,
        });
        ordinal += 1;
        // forall a i j v. distinct(i, j) => select(store(a, i, v), j) = select(a, j)
        let a = next_binder;
        next_binder += 1;
        let i = next_binder;
        next_binder += 1;
        let j = next_binder;
        next_binder += 1;
        let v = next_binder;
        next_binder += 1;
        let ba = push_bound(&mut augmented, a, array_id);
        let bi = push_bound(&mut augmented, i, index_id);
        let bj = push_bound(&mut augmented, j, index_id);
        let bv = push_bound(&mut augmented, v, elem_id);
        let stored = push_function(&mut augmented, store, &[ba, bi, bv], array_id);
        let read = push_function(&mut augmented, select, &[stored, bj], elem_id);
        let base = push_function(&mut augmented, select, &[ba, bj], elem_id);
        let eq = push_core(&mut augmented, "=", &[read, base]);
        let distinct = push_core(&mut augmented, "distinct", &[bi, bj]);
        let implication = push_core(&mut augmented, "=>", &[distinct, eq]);
        let root = push_forall(
            &mut augmented,
            &[(a, array_id), (i, index_id), (j, index_id), (v, elem_id)],
            implication,
        );
        augmented.assertions.push(super::source::Assertion {
            occurrence: (usize::MAX, ordinal),
            name: None,
            root,
        });
        ordinal += 1;
    }
    Ok((ordinal > 0).then_some(augmented))
}

pub(super) fn lower(
    erased: &Erased,
    control: &CheckControl,
) -> Result<(Session, QuerySnapshot, Vec<Sort>, Vec<Declaration>)> {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::Uf,
        ..SessionConfig::default()
    })
    .map_err(error)?;
    let mut sorts = vec![session.bool_sort()];
    for id in 1..erased.sorts.len() {
        poll(control)?;
        sorts.push(session.declare_sort(format!("s{id}")).map_err(error)?);
    }
    let mut functions = Vec::new();
    for (id, key) in erased.functions.iter().enumerate() {
        poll(control)?;
        let lookup = |sort: &super::source::Sort| -> Result<Sort> {
            erased
                .sorts
                .iter()
                .position(|s| s == sort)
                .map(|id| sorts[id])
                .ok_or("missing abstraction sort".into())
        };
        let arguments = key
            .signature
            .arguments
            .iter()
            .map(lookup)
            .collect::<Result<Vec<_>>>()?;
        functions.push(
            session
                .declare(format!("f{id}"), &arguments, lookup(&key.signature.result)?)
                .map_err(error)?,
        );
    }
    let mut memo = HashMap::new();
    for assertion in &erased.assertions {
        let term = build(
            erased,
            assertion.root,
            &[],
            &sorts,
            &functions,
            &mut session,
            &mut memo,
            control,
        )?;
        session.assert(term, None).map_err(error)?;
    }
    let (limits, capture) = control.capture_control();
    let prepared = session
        .prepare_controlled_query_inputs_with_control(&[], limits, capture)
        .map_err(error)?;
    if prepared.snapshot().is_none() {
        return Err("UF capture incomplete".into());
    }
    let (snapshot, _) = prepared.into_ready().map_err(error)?;
    Ok((session, snapshot, sorts, functions))
}

#[allow(clippy::too_many_arguments)]
fn build(
    erased: &Erased,
    id: usize,
    environment: &[usize],
    sorts: &[Sort],
    functions: &[Declaration],
    session: &mut Session,
    memo: &mut HashMap<(usize, Vec<usize>), Term>,
    control: &CheckControl,
) -> Result<Term> {
    let root = (id, environment.to_vec());
    let mut pending = vec![(id, environment.to_vec(), false)];
    while let Some((id, environment, ready)) = pending.pop() {
        poll(control)?;
        let key = (id, environment.clone());
        if memo.contains_key(&key) {
            continue;
        }
        let node = erased.terms.get(id).ok_or("missing abstract term")?;
        if !ready && !node.arguments.is_empty() {
            let mut inner = environment.clone();
            if let AbstractOperator::Quantifier(_, binders) = &node.operator {
                inner.extend(binders.iter().map(|(id, _)| *id));
            }
            pending.push((id, environment, true));
            pending.extend(
                node.arguments
                    .iter()
                    .rev()
                    .map(|&child| (child, inner.clone(), false)),
            );
            continue;
        }
        let term = match &node.operator {
            AbstractOperator::Bound(id) => {
                let index = environment
                    .iter()
                    .rev()
                    .position(|bound| bound == id)
                    .ok_or("unbound abstract variable")?;
                session
                    .bound_variable(u32::try_from(index).map_err(error)?, sorts[node.sort])
                    .map_err(error)?
            }
            AbstractOperator::Quantifier(universal, binders) => {
                let mut inner = environment.clone();
                inner.extend(binders.iter().map(|(id, _)| *id));
                let [body] = node.arguments.as_slice() else {
                    return Err("abstract quantifier arity".into());
                };
                let mut body = *memo
                    .get(&(*body, inner))
                    .ok_or("missing abstract quantifier body")?;
                for (_, sort) in binders.iter().rev() {
                    body = if *universal {
                        session.forall(sorts[*sort], body)
                    } else {
                        session.exists(sorts[*sort], body)
                    }
                    .map_err(error)?;
                }
                body
            }
            operator => {
                let arguments = node
                    .arguments
                    .iter()
                    .map(|&child| {
                        memo.get(&(child, environment.clone()))
                            .copied()
                            .ok_or_else(|| "missing abstract operand".into())
                    })
                    .collect::<Result<Vec<_>>>()?;
                let operator = match operator {
                    AbstractOperator::Bool(value) => Operator::BoolConst(*value),
                    AbstractOperator::Core(name) => core(name)?,
                    AbstractOperator::Function(id) => {
                        Operator::Apply(*functions.get(*id).ok_or("missing abstract function")?)
                    }
                    _ => unreachable!(),
                };
                session.construct(operator, &arguments).map_err(error)?
            }
        };
        memo.insert(key, term);
    }
    memo.get(&root)
        .copied()
        .ok_or("missing abstract result".into())
}

pub(super) fn check_target(
    erased: &Erased,
    snapshot: &QuerySnapshot,
    sorts: &[Sort],
    functions: &[Declaration],
    control: &CheckControl,
) -> Result<()> {
    poll(control)?;
    if sorts.len() != erased.sorts.len()
        || functions.len() != erased.functions.len()
        || sorts.first() != Some(&snapshot.bool_sort())
        || sorts.iter().copied().collect::<HashSet<_>>().len() != sorts.len()
        || functions.iter().copied().collect::<HashSet<_>>().len() != functions.len()
        || !snapshot.assumptions().is_empty()
    {
        return Err("changed abstract signature roster".into());
    }
    for (key, &declaration) in erased.functions.iter().zip(functions) {
        poll(control)?;
        let actual = snapshot
            .declaration(declaration)
            .ok_or("missing captured abstract declaration")?;
        let mapped = |sort: &super::source::Sort| -> Result<Sort> {
            erased
                .sorts
                .iter()
                .position(|s| s == sort)
                .map(|id| sorts[id])
                .ok_or("unbound source sort".into())
        };
        if actual.result != mapped(&key.signature.result)?
            || actual.arguments
                != key
                    .signature
                    .arguments
                    .iter()
                    .map(mapped)
                    .collect::<Result<Vec<_>>>()?
        {
            return Err("changed captured abstract signature".into());
        }
    }
    let view = snapshot.original_view().map_err(error)?;
    let roots = view.assertions().map(|a| a.root).collect::<Vec<_>>();
    if roots.len() != erased.assertions.len() {
        return Err("changed abstract assertion roster".into());
    }
    let mut pending = roots
        .into_iter()
        .zip(&erased.assertions)
        .map(|(actual, expected)| (expected.root, actual, Vec::new()))
        .collect::<Vec<_>>();
    let mut visited = HashSet::new();
    while let Some((id, actual, environment)) = pending.pop() {
        poll(control)?;
        if !visited.insert((id, actual, environment.clone())) {
            continue;
        }
        let expected = erased.terms.get(id).ok_or("missing bound abstract node")?;
        let (kind, sort, arguments, binders) = match actual {
            OriginalFormulaRef::Ground(term) => {
                let node = snapshot
                    .term(term)
                    .ok_or("missing captured ground abstract node")?;
                (
                    OriginalKind::Ground(node.operator),
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Ground)
                        .collect::<Vec<_>>(),
                    Vec::new(),
                )
            }
            OriginalFormulaRef::Syntax(id) => {
                let node = view.node(id).map_err(error)?;
                (
                    node.kind,
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax)
                        .collect::<Vec<_>>(),
                    node.binders.to_vec(),
                )
            }
        };
        if sort != sorts[expected.sort] {
            return Err("changed captured abstract sort".into());
        }
        match &expected.operator {
            AbstractOperator::Quantifier(universal, variables) => {
                let expected_kind = if *universal {
                    OriginalKind::Forall
                } else {
                    OriginalKind::Exists
                };
                if kind != expected_kind || arguments.len() != 1 {
                    return Err("changed abstract binder kind".into());
                }
                let mut variables = variables.clone();
                let mut body = expected.arguments[0];
                while let AbstractOperator::Quantifier(next, more) = &erased.terms[body].operator {
                    if next != universal {
                        break;
                    }
                    variables.extend_from_slice(more);
                    body = erased.terms[body].arguments[0];
                }
                if binders
                    != variables
                        .iter()
                        .map(|(_, id)| sorts[*id])
                        .collect::<Vec<_>>()
                {
                    return Err("changed abstract binder sorts".into());
                }
                let mut inner = environment;
                inner.extend(variables.iter().map(|(id, _)| *id));
                pending.push((body, arguments[0], inner));
            }
            AbstractOperator::Bound(id) => {
                let index = environment
                    .iter()
                    .rev()
                    .position(|bound| bound == id)
                    .ok_or("unbound captured abstract variable")?;
                if kind != OriginalKind::Bound(u32::try_from(index).map_err(error)?)
                    || !arguments.is_empty()
                {
                    return Err("changed abstract variable".into());
                }
            }
            operator => {
                let op = match operator {
                    AbstractOperator::Bool(value) => Operator::BoolConst(*value),
                    AbstractOperator::Core(name) => core(name)?,
                    AbstractOperator::Function(id) => Operator::Apply(functions[*id]),
                    _ => unreachable!(),
                };
                if kind != OriginalKind::Ground(op) || arguments.len() != expected.arguments.len() {
                    return Err("changed captured abstract operator".into());
                }
                pending.extend(
                    expected
                        .arguments
                        .iter()
                        .copied()
                        .zip(arguments)
                        .map(|(expected, actual)| (expected, actual, environment.clone())),
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn target_for_test(
    erased: &Erased,
    control: &CheckControl,
) -> Result<(Session, QuerySnapshot, Vec<Sort>, Vec<Declaration>)> {
    lower(erased, control)
}
