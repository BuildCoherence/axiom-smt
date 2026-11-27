use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::original::Originals;
use super::pipe::{self, Limits, Outcome};
use super::{finite_ite, Failure, Lowered, Meter};
use crate::certify::real_eval::{RealEvalValue, RealModel, RealSort};
use crate::certify::real_rewrite::CheckedRewrite;
use crate::check_control::{CheckControl, StopReason};
use crate::elaboration::real_syntax::lowering::pipe::Parsed;
use crate::elaboration::real_syntax::lowering::{bind_integer_search_view, Bound};
use crate::engine::theory::lra::integer_join::{self, JoinAnswer, JoinRun};
use crate::engine::theory::lra::problem::Problem;
use crate::exact::{ExactInteger, ExactRational};

pub(super) mod detector;
#[cfg(test)]
mod dump;
mod schedule;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(crate) struct RewriteSession {
    disabled: Cell<bool>,
    preparation_enabled: Cell<bool>,
    preparation: RefCell<Option<integer_join::IntegerPreparation>>,
}

impl RewriteSession {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn disabled(&self) -> bool {
        self.disabled.get()
    }

    pub(crate) fn disable(&self) {
        self.disabled.set(true);
        self.clear_preparation();
    }

    pub(crate) fn clear_preparation(&self) {
        self.preparation_enabled.set(false);
        self.preparation.borrow_mut().take();
    }

    pub(crate) fn enable_preparation(&self) {
        self.preparation_enabled.set(!self.disabled.get());
    }

    #[cfg(test)]
    pub(super) fn preparation_epoch_for_test(&self) -> Option<u64> {
        self.preparation.borrow().as_ref()?.epoch_for_test()
    }
}

pub(super) enum Attempt {
    Sat { model: RealModel, verdict: String },
    Unsat,
    Original(JoinRun),
    Fallback,
    Stopped(StopReason),
}

struct SearchView<'a> {
    checked: CheckedRewrite<'a>,
    lowered: Lowered,
    problem: Rc<Problem>,
    native: RefCell<NativeProbe>,
    #[cfg(feature = "certify")]
    binding: RewriteBinding,
}

#[cfg(feature = "certify")]
struct RewriteBinding {
    problem: Rc<Problem>,
    token: Rc<()>,
}

struct RewriteBudget {
    control: Rc<CheckControl>,
    work: usize,
    bits: usize,
}

impl RewriteBudget {
    fn control(parent: &Rc<CheckControl>) -> Rc<CheckControl> {
        parent.remaining().map_or_else(
            || parent.clone(),
            |remaining| Rc::new(parent.within(remaining / 4)),
        )
    }

    #[cfg(test)]
    fn new(originals: &Originals, parent: &Rc<CheckControl>, bits: usize) -> Option<Self> {
        Self::with_control(originals, Self::control(parent), bits)
    }

    fn with_control(originals: &Originals, control: Rc<CheckControl>, bits: usize) -> Option<Self> {
        let mut size = originals
            .nodes
            .len()
            .checked_add(originals.roots.len())?
            .checked_add(1)?;
        for node in &originals.nodes {
            control.poll().ok()?;
            size = size.checked_add(node.args.len())?;
            if let Some(value) = &node.constant {
                let limbs = usize::try_from(value.numerator().significant_bits())
                    .ok()?
                    .checked_div(usize::try_from(usize::BITS).ok()?)?
                    .checked_add(1)?;
                size = size.checked_add(limbs)?;
            }
        }
        let work = size
            .checked_mul(size)?
            .checked_mul(usize::try_from(size.ilog2()).ok()?.checked_add(1)?)?;
        Some(Self {
            control,
            work,
            bits,
        })
    }

    fn meter(&self) -> Meter<'_> {
        Meter {
            control: &self.control,
            used: 0,
            bound: self.work,
            bits: self.bits,
        }
    }
}

fn fallback(parent: &CheckControl) -> Attempt {
    match parent.poll() {
        Ok(()) => Attempt::Fallback,
        Err(reason) => Attempt::Stopped(reason),
    }
}

fn fallback_within(parent: &Rc<CheckControl>, optional: &Rc<CheckControl>) -> Attempt {
    if !Rc::ptr_eq(parent, optional) {
        if let Err(reason) = parent.propagate_stop(optional) {
            return Attempt::Stopped(reason);
        }
    }
    fallback(parent)
}

fn stage<T>(_name: &str, result: Result<T, Failure>) -> Result<T, Failure> {
    #[cfg(any(test, debug_assertions))]
    if let Err(error) = &result {
        if std::env::var_os("LIA_ITE_DIAGNOSTICS").is_some() {
            eprintln!("LIA_ITE preparation_failed stage={_name} reason={error:?}");
        }
    }
    result
}

fn prepare<'a>(
    originals: &'a Originals,
    parsed: &Parsed,
    budget: &RewriteBudget,
) -> Result<Option<SearchView<'a>>, Failure> {
    let mut meter = budget.meter();
    let Some(rewritten) = stage("rewrite", finite_ite::rewrite(originals, &mut meter))? else {
        return Ok(None);
    };
    let checked = stage(
        "relation",
        finite_ite::check(originals, rewritten, &mut meter),
    )?;
    bind_checked(parsed, checked, budget, &mut meter).map(Some)
}

fn bind_checked<'a>(
    parsed: &Parsed,
    checked: CheckedRewrite<'a>,
    budget: &RewriteBudget,
    meter: &mut Meter<'_>,
) -> Result<SearchView<'a>, Failure> {
    let lowered = stage("lowering", super::lower(checked.originals(), meter))?;
    let problem = stage("backend", super::backend::problem(&lowered, meter))?;
    stage(
        "binding",
        bind_integer_search_view(
            parsed,
            checked.original(),
            checked.originals(),
            &lowered,
            &problem,
            &budget.control,
        )
        .map_err(|error| {
            Failure::Refused(super::Refusal::Unbound(format!(
                "rewritten binding: {error:?}"
            )))
        }),
    )?;
    budget.control.poll().map_err(Failure::Stopped)?;
    let problem = Rc::new(problem);
    #[cfg(feature = "certify")]
    let binding = RewriteBinding {
        problem: problem.clone(),
        token: Rc::new(()),
    };
    Ok(SearchView {
        checked,
        lowered,
        problem,
        native: RefCell::new(NativeProbe::default()),
        #[cfg(feature = "certify")]
        binding,
    })
}

enum Candidate {
    Model(Vec<ExactRational>),
    Unsat,
    NoModel,
    Stopped,
}

#[derive(Default)]
struct NativeProbe {
    search: Option<integer_join::NativeIntegerSearch>,
    decided: Option<Candidate>,
}

fn native_candidate(
    view: &SearchView,
    control: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
) -> Candidate {
    if control.poll().is_err() {
        return Candidate::Stopped;
    }
    let mut native = view.native.borrow_mut();
    if let Some(candidate) = &native.decided {
        return copy_candidate(candidate, control);
    }
    let search = native.search.get_or_insert_with(|| {
        if session.preparation_enabled.get() {
            integer_join::NativeIntegerSearch::with_preparation(
                view.problem.clone(),
                limits.branches,
                limits.pivots,
                session
                    .preparation
                    .borrow_mut()
                    .take()
                    .unwrap_or_else(integer_join::IntegerPreparation::new),
            )
        } else {
            integer_join::NativeIntegerSearch::new(
                view.problem.clone(),
                limits.branches,
                limits.pivots,
            )
        }
    });
    let result = search.advance(control.clone());
    let candidate = checked_candidate(view, control, result.answer);
    if control.work_stopped() && !search.completed() {
        return candidate;
    }
    let search = native.search.take().expect("native search was advanced");
    if session.preparation_enabled.get() {
        *session.preparation.borrow_mut() = Some(search.into_preparation());
    }
    native.decided = Some(candidate);
    copy_candidate(native.decided.as_ref().unwrap(), control)
}

fn copy_candidate(candidate: &Candidate, control: &CheckControl) -> Candidate {
    match candidate {
        Candidate::Model(values) => {
            let mut copied = Vec::new();
            if copied.try_reserve_exact(values.len()).is_err() {
                return Candidate::NoModel;
            }
            for value in values {
                if control.poll().is_err() {
                    return Candidate::Stopped;
                }
                copied.push(value.clone());
            }
            Candidate::Model(copied)
        }
        Candidate::Unsat => Candidate::Unsat,
        Candidate::NoModel => Candidate::NoModel,
        Candidate::Stopped => Candidate::Stopped,
    }
}

fn find_candidate(
    view: &SearchView,
    budget: &RewriteBudget,
    limits: Limits,
    session: &RewriteSession,
) -> Candidate {
    #[cfg(feature = "certify")]
    {
        probe_then_full(
            &budget.control,
            |control| native_candidate(view, &control, limits, session),
            |control| {
                let answer = integer_join::check_integer_full(
                    &view.binding.problem,
                    control.clone(),
                    limits.branches,
                    limits.pivots,
                    view.binding.token.clone(),
                );
                checked_candidate(view, &control, answer.answer)
            },
        )
    }
    #[cfg(not(feature = "certify"))]
    {
        native_candidate(view, &budget.control, limits, session)
    }
}

#[cfg(feature = "certify")]
fn probe_then_full(
    control: &Rc<CheckControl>,
    mut probe: impl FnMut(Rc<CheckControl>) -> Candidate,
    mut full: impl FnMut(Rc<CheckControl>) -> Candidate,
) -> Candidate {
    if control.poll().is_err() {
        return Candidate::Stopped;
    }
    let candidate = probe(control.clone());
    if control.poll().is_err() {
        return Candidate::Stopped;
    }
    match candidate {
        answer @ (Candidate::Model(_) | Candidate::Stopped) => answer,
        Candidate::NoModel | Candidate::Unsat => {
            let candidate = full(control.clone());
            if control.poll().is_err() {
                Candidate::Stopped
            } else {
                candidate
            }
        }
    }
}

fn checked_candidate(
    view: &SearchView<'_>,
    control: &CheckControl,
    answer: JoinAnswer,
) -> Candidate {
    #[cfg(not(feature = "certify"))]
    let _ = (view, control);
    match answer {
        JoinAnswer::DefaultSat { values } | JoinAnswer::CheckedSat { values } => {
            Candidate::Model(values)
        }
        #[cfg(not(feature = "certify"))]
        JoinAnswer::DefaultUnsat => Candidate::Unsat,
        #[cfg(feature = "certify")]
        JoinAnswer::FullUnsat { receipt }
            if Rc::ptr_eq(&view.problem, &view.binding.problem)
                && receipt.verifies(&view.binding.token, control) =>
        {
            Candidate::Unsat
        }
        JoinAnswer::Stopped(_) => Candidate::Stopped,
        _ => Candidate::NoModel,
    }
}

fn model(
    originals: &Originals,
    view: &SearchView,
    integers: &[ExactRational],
    meter: &mut Meter<'_>,
) -> Result<RealModel, Failure> {
    for value in integers {
        meter.take(1)?;
        if value.denominator() != ExactInteger::from(1) {
            return Err(Failure::Defect("nonintegral rewritten candidate".into()));
        }
        meter.value(value)?;
    }
    let mut values = Vec::new();
    let mut symbols = Vec::new();
    for (index, symbol) in view.checked.originals().symbols.iter().enumerate() {
        meter.take(1)?;
        let index = u32::try_from(index).map_err(|_| Failure::Incomplete {
            stage: "rewrite-model-symbols",
            bound: originals.symbols.len(),
        })?;
        let value = match symbol.result_sort {
            RealSort::Int => match view.lowered.integer_symbols.get(&index) {
                None => RealEvalValue::Int(rug::Integer::from(0)),
                Some(&id) => {
                    let id = usize::try_from(id)
                        .map_err(|_| Failure::Defect("rewrite model index".into()))?;
                    let value = integers
                        .get(id)
                        .ok_or_else(|| Failure::Defect("missing rewritten integer".into()))?;
                    RealEvalValue::Int(value.numerator().to_rug())
                }
            },
            RealSort::Boolean => match view.lowered.boolean_symbols.get(&index) {
                None => RealEvalValue::Boolean(false),
                Some(&id) => {
                    let id = view
                        .lowered
                        .input
                        .integer_variables
                        .checked_add(id)
                        .ok_or_else(|| Failure::Defect("rewrite proxy capacity".into()))?;
                    let value = integers
                        .get(
                            usize::try_from(id)
                                .map_err(|_| Failure::Defect("rewrite proxy index".into()))?,
                        )
                        .ok_or_else(|| Failure::Defect("missing rewritten Boolean".into()))?;
                    if value == &super::q(0) {
                        RealEvalValue::Boolean(false)
                    } else if value == &super::q(1) {
                        RealEvalValue::Boolean(true)
                    } else {
                        return Err(Failure::Defect("invalid rewritten Boolean".into()));
                    }
                }
            },
            _ => return Err(Failure::Defect("rewritten symbol sort".into())),
        };
        let id = u32::try_from(values.len())
            .map_err(|_| Failure::Defect("rewritten model capacity".into()))?;
        values.push(value);
        symbols.push(Some(id));
    }
    Ok(RealModel {
        symbols: originals.symbols.clone().into(),
        values: values.into(),
        symbol_values: symbols.into(),
        interpretations: vec![None; originals.symbols.len()].into(),
        exceptional: Box::new([]),
    })
}

fn eligible(originals: &Originals, control: &CheckControl) -> bool {
    let candidates = match detector::candidates(originals, control) {
        Ok(candidates) if !candidates.is_empty() => candidates,
        _ => return false,
    };
    matches!(
        detector::eligible(originals, &candidates, control),
        Ok(true)
    )
}

#[cfg(test)]
pub(super) fn attempt(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    parent: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
) -> Attempt {
    let optional = RewriteBudget::control(parent);
    if !eligible(originals, &optional) {
        return fallback_within(parent, &optional);
    }
    attempt_with_control(originals, parsed, binding, &optional, limits, session)
}

#[cfg(test)]
fn attempt_with_control(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    control: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
) -> Attempt {
    let Some(budget) = RewriteBudget::with_control(originals, control.clone(), limits.bits) else {
        return fallback(control);
    };
    let view = match prepare(originals, parsed, &budget) {
        Ok(Some(view)) => view,
        Ok(None) | Err(_) => return fallback(control),
    };
    attempt_prepared(originals, parsed, binding, &view, &budget, limits, session)
}

#[allow(clippy::too_many_arguments)]
fn attempt_prepared(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    view: &SearchView<'_>,
    budget: &RewriteBudget,
    limits: Limits,
    session: &RewriteSession,
) -> Attempt {
    let control = &budget.control;
    let values = match find_candidate(view, budget, limits, session) {
        Candidate::Model(values) => values,
        Candidate::Unsat => return publish_unsat(control),
        Candidate::NoModel | Candidate::Stopped => return fallback(control),
    };
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let candidate = match model(originals, view, &values, &mut meter) {
        Ok(model) => model,
        Err(_) => return fallback(control),
    };
    let verdict = match pipe::validate_candidate(originals, &candidate, limits, control) {
        Ok(verdict) => verdict,
        Err(Outcome::Stopped(_)) => return fallback(control),
        Err(_) => {
            session.disable();
            return fallback(control);
        }
    };
    match pipe::judged(binding, parsed, candidate) {
        Ok(model) => Attempt::Sat { model, verdict },
        Err(_) => {
            session.disable();
            fallback(control)
        }
    }
}

fn publish_unsat(control: &CheckControl) -> Attempt {
    match control.poll() {
        Ok(()) => Attempt::Unsat,
        Err(reason) => Attempt::Stopped(reason),
    }
}

pub(super) fn race_attempt(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    parent: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
    original: impl FnMut(Rc<CheckControl>) -> JoinRun,
) -> Attempt {
    let optional = RewriteBudget::control(parent);
    if !eligible(originals, &optional) {
        return fallback_within(parent, &optional);
    }
    race_eligible(
        originals,
        parsed,
        binding,
        parent,
        limits,
        session,
        schedule::INITIAL_WORK,
        original,
    )
}

#[allow(clippy::too_many_arguments)]
fn race_eligible(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    parent: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
    initial_work: usize,
    original: impl FnMut(Rc<CheckControl>) -> JoinRun,
) -> Attempt {
    race_eligible_stages(
        originals,
        parsed,
        binding,
        parent,
        limits,
        session,
        initial_work,
        initial_work,
        original,
    )
}

#[allow(clippy::too_many_arguments)]
fn race_eligible_stages(
    originals: &Originals,
    parsed: &Parsed,
    binding: &Bound,
    parent: &Rc<CheckControl>,
    limits: Limits,
    session: &RewriteSession,
    preparation_work: usize,
    search_work: usize,
    original: impl FnMut(Rc<CheckControl>) -> JoinRun,
) -> Attempt {
    let optional = RewriteBudget::control(parent);
    let mut prepared = None;
    race_prepared_stages(
        parent,
        preparation_work,
        search_work,
        |preparation, child| {
            let (view, work) = match &mut prepared {
                Some(ready) => ready,
                vacant @ None => {
                    let control = Rc::new(preparation.within_deadline_of(&optional));
                    let ready =
                        RewriteBudget::with_control(originals, control.clone(), limits.bits)
                            .and_then(|budget| {
                                prepare(originals, parsed, &budget)
                                    .ok()
                                    .flatten()
                                    .map(|view| (view, budget.work))
                            })
                            .filter(|_| control.poll().is_ok());
                    if let Err(reason) = parent.propagate_stop(&control) {
                        return Attempt::Stopped(reason);
                    }
                    if control.work_stopped() {
                        let _ = preparation.exhaust(crate::check_control::ResourceKind::Steps);
                    }
                    let Some(ready) = ready else {
                        return fallback_within(parent, &control);
                    };
                    vacant.insert(ready)
                }
            };
            if let Err(reason) = parent.poll() {
                return Attempt::Stopped(reason);
            }
            attempt_prepared(
                originals,
                parsed,
                binding,
                view,
                &RewriteBudget {
                    control: child,
                    work: *work,
                    bits: limits.bits,
                },
                limits,
                session,
            )
        },
        original,
    )
}

#[cfg(test)]
fn race_prepared(
    parent: &Rc<CheckControl>,
    initial_work: usize,
    mut rewritten: impl FnMut(Rc<CheckControl>) -> Attempt,
    original: impl FnMut(Rc<CheckControl>) -> JoinRun,
) -> Attempt {
    race_prepared_stages(
        parent,
        initial_work,
        initial_work,
        |_, search| rewritten(search),
        original,
    )
}

fn race_prepared_stages(
    parent: &Rc<CheckControl>,
    preparation_work: usize,
    search_work: usize,
    mut rewritten: impl FnMut(Rc<CheckControl>, Rc<CheckControl>) -> Attempt,
    mut original: impl FnMut(Rc<CheckControl>) -> JoinRun,
) -> Attempt {
    let mut original_fallback = None;
    match schedule::race_with_stage_slices(
        parent,
        |preparation, search| match rewritten(preparation, search) {
            answer @ (Attempt::Sat { .. } | Attempt::Unsat) => schedule::Slice::Complete(answer),
            _ => schedule::Slice::Refused,
        },
        |child| {
            let answer = original(child.clone());
            if child.work_stopped() {
                schedule::Slice::Refused
            } else if matches!(
                &answer.answer,
                JoinAnswer::CheckedSat { .. }
                    | JoinAnswer::DefaultSat { .. }
                    | JoinAnswer::DefaultUnsat
                    | JoinAnswer::CheckedUnsat
                    | JoinAnswer::FullUnsat { .. }
            ) {
                schedule::Slice::Complete(answer)
            } else {
                original_fallback = Some(answer);
                schedule::Slice::Refused
            }
        },
        preparation_work,
        search_work,
    ) {
        Ok(schedule::Winner::Rewritten(answer)) => answer,
        Ok(schedule::Winner::Original(answer)) => Attempt::Original(answer),
        Ok(schedule::Winner::Refused) => {
            original_fallback.map_or_else(|| fallback(parent), Attempt::Original)
        }
        Err(reason) => Attempt::Stopped(reason),
    }
}
