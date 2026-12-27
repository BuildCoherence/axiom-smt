//! Uninterpreted functions and arrays over arithmetic. Each check reads the live commands as one term graph. QF_UFIDL first
//! tries a finite-domain function model, then uses refinement over the arithmetic lane like the
//! other logics. SAT is published only after the judge evaluates every live
//! assertion true on the printed model, read from the commands as parsed. A refutation of an admitted round, original roots and kernel-derived lemmas, is
//! published as `unsat` when its evidence reaches the build's required level and an independent
//! read binds its roots to the live parsed assertions. Every other outcome
//! answers `unknown` with its reason kept for the route.

use std::collections::HashSet;
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{Node, NodeKind, SExpr, SExprKind, TokenKind};

use super::{named_core, Decision, ScriptDriver};

mod admission;
mod affine_model;
mod array_model;
mod array_slice;
mod binding;
mod boolean_arguments;
mod core;
mod datatype;
mod datatype_subset;
#[cfg(feature = "certify")]
mod equality_fallback;
mod existential;
mod finite_domain;
mod ground;
mod judge;
mod mixed;
mod modulo_model;
pub(super) use mixed::literal_false_root;
mod model;
mod model_screen;
#[cfg(feature = "certify")]
mod prefix_exists;
#[cfg(all(test, feature = "certify"))]
mod prefix_exists_tests;
mod refine;
mod sort;
mod term;

/// The evidence a published `unsat` needs in a build without `certify`: `Lemma`, the ruled
/// default, publishes only a certified refutation; `Trusted` is the one switch for a trusted
/// default build, and it still admits every round and binds every lemma.
const DEFAULT_BUILD_UNSAT_LEVEL: UnsatEvidenceLevel = UnsatEvidenceLevel::Lemma;

/// The evidence a published `unsat` needs in this build: a certify build always needs `Lemma`.
const REQUIRED_UNSAT_LEVEL: UnsatEvidenceLevel = if cfg!(feature = "certify") {
    UnsatEvidenceLevel::Lemma
} else {
    DEFAULT_BUILD_UNSAT_LEVEL
};

pub(crate) fn model_values(
    commands: &[&SExpr],
    printed: &str,
    terms: &[Node<'_>],
    real: bool,
    control: &CheckControl,
) -> Result<Vec<String>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    let values = judge::values(commands, printed, terms, real);
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    values
}

#[cfg(feature = "certify")]
pub(super) fn ground_commands<'a>(
    levels: &'a [Vec<SExpr>],
    control: &CheckControl,
) -> Result<Option<Vec<&'a SExpr>>, String> {
    let globals = HashSet::new();
    let Some(projected) = ground::prepare_if_ground(levels, &globals, false)? else {
        return Ok(None);
    };
    binding::projection::verify(levels, &projected, &globals, control).map(Some)
}

pub(super) fn projected_definitions(
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<Vec<Vec<SExpr>>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    let globals = HashSet::new();
    let projected = ground::prepare_definitions(levels, &globals, false);
    #[cfg(test)]
    let projected = {
        let mut projected = projected;
        binding::projection::tamper::apply(&mut projected);
        projected
    };
    binding::projection::verify(levels, &projected, &globals, control)?;
    Ok(projected)
}

#[cfg(feature = "certify")]
pub(super) fn native_ground(
    commands: &[&SExpr],
    logic: crate::query::Logic,
    control: &CheckControl,
) -> Result<Decision, String> {
    match mixed::native(commands, logic, control)? {
        Ok(_) => Ok(Decision::Sat),
        Err(level) if level.satisfies(REQUIRED_UNSAT_LEVEL) => Ok(Decision::Unsat),
        Err(_) => Ok(Decision::Unknown),
    }
}

fn head_control(control: &CheckControl, work: usize) -> CheckControl {
    let bounded = control.within_work(work);
    match control.remaining() {
        Some(left) => bounded.within(left / 2),
        None => bounded,
    }
}

#[cfg(feature = "certify")]
fn is_abv_sort(sort: &term::Sort) -> bool {
    match sort {
        term::Sort::Bool | term::Sort::BitVec(_) => true,
        term::Sort::Array(index, element) => is_abv_sort(index) && is_abv_sort(element),
        term::Sort::Int | term::Sort::Real => false,
    }
}

#[cfg(feature = "certify")]
fn is_abv_script(script: &term::Script) -> bool {
    script.functions.is_empty()
        && script.constants.iter().all(|(_, sort)| is_abv_sort(sort))
        && (0..script.arena.len()).all(|id| is_abv_sort(script.arena.sort(id as term::Id)))
}

#[cfg(feature = "certify")]
pub(super) fn mixed_ground_model(
    levels: &[Vec<SExpr>],
    control: &Rc<CheckControl>,
) -> Result<Option<Decision>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    let Some(commands) = ground_commands(levels, control)? else {
        return prefix_ground_model(levels, control);
    };
    let script = term::ReadCache::mixed(false).read(levels)?;
    if !is_abv_script(&script) {
        return Ok(None);
    }
    let model = match mixed::solve(&script, levels, false, control)? {
        Ok(model) => model,
        Err(_) => return Ok(None),
    };
    let printed = model::print(&script, &model)?;
    judge::judge(&commands, &printed)
        .map_err(|reason| format!("model refused by the judge: {reason}"))?;
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    Ok(Some(Decision::Sat))
}

#[cfg(feature = "certify")]
fn prefix_ground_model(
    levels: &[Vec<SExpr>],
    control: &Rc<CheckControl>,
) -> Result<Option<Decision>, String> {
    let Some(expanded) = prefix_exists::expand(levels, control)? else {
        return Ok(None);
    };
    if ground_commands(&expanded, control)?.is_none() {
        return Ok(None);
    }
    let script = term::ReadCache::mixed(false).read(&expanded)?;
    if !is_abv_script(&script) {
        return Ok(None);
    }
    let model = match mixed::solve(&script, &expanded, false, control) {
        Ok(Ok(model)) => model,
        Ok(Err(_)) | Err(_) => {
            control
                .poll()
                .map_err(|stop| format!("stopped: {stop:?}"))?;
            return Ok(None);
        }
    };
    let printed = model::print(&script, &model)?;
    let projected = projected_definitions(levels, control)?;
    let judged: Vec<&SExpr> = projected.iter().flat_map(|level| level.iter()).collect();
    judge::judge(&judged, &printed)
        .map_err(|reason| format!("model refused by the judge: {reason}"))?;
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    Ok(Some(Decision::Sat))
}

fn combination_control(control: &CheckControl, work: usize) -> CheckControl {
    let bounded = control.within_work(work);
    match control.remaining() {
        Some(left) => bounded.within(left / 4),
        None => bounded,
    }
}

fn replay_candidate(
    script: &mut term::Script,
    commands: &[&SExpr],
    records: &[crate::certify::ufla::LemmaRecord],
    real: bool,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    let level = refine::replay(script, records, real, control)?;
    binding::bind(commands, script, real, control).ok()?;
    Some(level)
}

#[cfg_attr(test, derive(Debug))]
enum DecisionFailure {
    LiveQuantifier,
    Incomplete(String),
    Refutation(String),
}

type PrintedModel = (String, Vec<(String, String)>);
type DecisionResult = Result<Result<PrintedModel, UnsatEvidenceLevel>, DecisionFailure>;

impl DecisionFailure {
    fn refutation(reason: String, control: &CheckControl) -> Self {
        match control.poll() {
            Ok(()) => Self::Refutation(reason),
            Err(stop) => Self::Incomplete(format!("stopped: {stop:?}")),
        }
    }
}

impl From<String> for DecisionFailure {
    fn from(reason: String) -> Self {
        Self::Incomplete(reason)
    }
}

pub(super) struct Driver {
    /// Whether the logic's numbers are Real rather than Int.
    real: bool,
    combine: bool,
    mixed: Option<crate::query::Logic>,
    integer_difference: bool,
    nonlinear: bool,
    datatype: Option<datatype::Mode>,
    minimize_datatype_core: bool,
    refuse_floor_and_is_int: bool,
    quantified: bool,
    #[cfg(feature = "certify")]
    equality_logic: Option<&'static str>,
    defer_sort_checks: bool,
    levels: Vec<Vec<SExpr>>,
    scope_generations: Vec<Rc<()>>,
    root_assertions: usize,
    model_screening: Vec<bool>,
    global_names: HashSet<usize>,
    read_cache: term::ReadCache,
    /// The last check's printed model and constant values, while that check stands.
    model: Option<(String, Vec<(String, String)>)>,
    incremental: Option<refine::Reuse>,
    combination_preparation: Option<refine::combination::Preparation>,
    previous_model: Option<model::Proposal>,
    earlier_model: Option<model::Proposal>,
    oldest_model: Option<model::Proposal>,
    /// Why the last check answered `unknown`.
    reason: Option<String>,
    /// The evidence level of the last check's `unsat`, while that check stands.
    unsat_level: Option<UnsatEvidenceLevel>,
    checked_elapsed: Duration,
    cores: bool,
    native: Option<refine::NativeRefutation>,
    mixed_receipt: Option<mixed::Refutation>,
}

impl Driver {
    pub(super) fn with_combination(logic: &str) -> Option<Self> {
        let mut driver = Self::new(logic)?;
        driver.combine = matches!(logic, "QF_UFLIA" | "QF_UFLRA" | "QF_UFIDL");
        Some(driver)
    }

    /// The driver of `logic`, if this family answers it.
    pub(super) fn new(logic: &str) -> Option<Self> {
        let real = match logic {
            "QF_UFLRA" | "QF_UFNRA" | "QF_BVLRA" | "UFNRA" => true,
            "QF_UFLIA" | "QF_UFIDL" | "QF_AUFLIA" | "QF_ALIA" | "QF_UFNIA" | "QF_ANIA"
            | "QF_AUFNIA" | "QF_UFBVLIA" | "QF_AUFBVLIA" | "QF_AUFBVNIA" | "ALIA" | "ANIA"
            | "UFNIA" | "AUFNIRA" => false,
            "QF_LIRA" | "QF_NIRA" | "QF_UFDTLIA" | "QF_UFDTLIRA" | "QF_UFDTNIA" | "QF_UFBVDT"
            | "UFDTNIA" => false,
            _ => return None,
        };
        let mixed = match logic {
            "QF_UFBVLIA" | "QF_BVLRA" => Some(crate::query::Logic::QfUfBv),
            "QF_AUFBVLIA" | "QF_AUFBVNIA" => Some(crate::query::Logic::QfAufbv),
            _ => None,
        };
        let defer_sort_checks = matches!(logic, "UFNIA" | "AUFNIRA" | "UFDTNIA" | "UFNRA");
        Some(Self {
            real,
            combine: false,
            mixed,
            integer_difference: logic == "QF_UFIDL",
            nonlinear: matches!(
                logic,
                "QF_UFNIA"
                    | "QF_UFNRA"
                    | "QF_ANIA"
                    | "QF_AUFNIA"
                    | "ANIA"
                    | "UFNIA"
                    | "AUFNIRA"
                    | "UFNRA"
            ),
            quantified: matches!(logic, "ALIA" | "ANIA") || defer_sort_checks,
            #[cfg(feature = "certify")]
            equality_logic: match logic {
                "UFNIA" => Some("UFNIA"),
                "UFNRA" => Some("UFNRA"),
                "AUFNIRA" => Some("AUFNIRA"),
                "UFDTNIA" => Some("UFDTNIA"),
                _ => None,
            },
            defer_sort_checks,
            datatype: match logic {
                "QF_UFDTLIA" => Some(datatype::Mode::Integer),
                "QF_LIRA" | "QF_NIRA" | "QF_UFDTLIRA" => Some(datatype::Mode::Real),
                "QF_UFDTNIA" | "UFDTNIA" => Some(datatype::Mode::Nonlinear),
                "QF_UFBVDT" => Some(datatype::Mode::BitVector),
                _ => None,
            },
            minimize_datatype_core: matches!(logic, "QF_UFDTLIA" | "QF_UFDTLIRA" | "QF_UFBVDT"),
            refuse_floor_and_is_int: matches!(logic, "QF_LIRA" | "QF_NIRA"),
            levels: vec![Vec::new()],
            scope_generations: vec![Rc::new(())],
            root_assertions: 0,
            model_screening: vec![true],
            global_names: HashSet::new(),
            read_cache: if mixed.is_some() {
                term::ReadCache::mixed(real)
            } else {
                term::ReadCache::with_boolean_arguments(real)
            },
            model: None,
            incremental: None,
            combination_preparation: None,
            previous_model: None,
            earlier_model: None,
            oldest_model: None,
            reason: None,
            unsat_level: None,
            checked_elapsed: Duration::ZERO,
            cores: false,
            native: None,
            mixed_receipt: None,
        })
    }

    pub(super) fn with_cores(logic: &str) -> Option<Self> {
        if !matches!(logic, "QF_UFIDL" | "QF_UFLIA" | "QF_UFLRA" | "QF_AUFLIA")
            || !cfg!(feature = "certify")
        {
            return None;
        }
        let mut driver = Self::new(logic)?;
        driver.cores = true;
        Some(driver)
    }

    fn invalidate(&mut self) {
        if let Some(reuse) = &mut self.incremental {
            reuse.clear_pending();
        }
        self.model = None;
        self.reason = None;
        self.unsat_level = None;
        self.checked_elapsed = Duration::ZERO;
        self.native = None;
        self.mixed_receipt = None;
    }

    /// Why the last check answered `unknown`, if it did.
    #[cfg(test)]
    pub(super) fn reason(&self) -> Option<&str> {
        self.reason.as_deref()
    }

    /// The evidence level of the last check's `unsat`, if it answered `unsat`.
    #[cfg(test)]
    pub(super) fn unsat_level(&self) -> Option<UnsatEvidenceLevel> {
        self.unsat_level
    }

    /// The model of a SAT check, or `Ok(Err(level))` for an `unsat` with its evidence level.
    fn decide(
        &mut self,
        control: &Rc<CheckControl>,
        required: UnsatEvidenceLevel,
    ) -> DecisionResult {
        self.decide_with_budget(control, required, usize::MAX)
    }

    fn decide_with_budget(
        &mut self,
        control: &Rc<CheckControl>,
        required: UnsatEvidenceLevel,
        head_budget: usize,
    ) -> DecisionResult {
        // These entry labels retain the existing Real relaxation. Unsupported conversions
        // must not fall through to a refutation of an independently retained subset.
        if self.refuse_floor_and_is_int {
            let mut pending: Vec<_> = self.levels.iter().flatten().collect();
            while let Some(form) = pending.pop() {
                control
                    .poll()
                    .map_err(|stop| format!("stopped: {stop:?}"))?;
                if let SExprKind::List(items) = &form.kind {
                    let head = items.first().and_then(|head| match term::list(head) {
                        Some([qualifier, name, _]) if term::reserved(qualifier) == Some("as") => {
                            term::atom(name)
                        }
                        _ => term::atom(head),
                    });
                    if matches!(head, Some("to_int" | "is_int")) {
                        return Err("to_int and is_int are outside the Real relaxation subset"
                            .to_owned()
                            .into());
                    }
                    pending.extend(items);
                }
            }
        }
        let ground = if self.quantified {
            match ground::prepare_if_ground(
                &self.levels,
                &self.global_names,
                self.defer_sort_checks,
            ) {
                Ok(Some(levels)) => Some(levels),
                Ok(None) => {
                    if self.nonlinear {
                        if let Some(answer) = existential::candidate(self, control) {
                            return Ok(answer);
                        }
                    } else if let Some(answer) =
                        existential::array_instances::candidate(self, control)
                    {
                        return Ok(answer);
                    }
                    return Err(DecisionFailure::LiveQuantifier);
                }
                Err(reason) => return Err(reason.into()),
            }
        } else {
            None
        };
        #[cfg(test)]
        let ground = ground.map(|mut levels| {
            binding::projection::tamper::apply(&mut levels);
            levels
        });
        let levels = ground.as_ref().unwrap_or(&self.levels);
        let commands: Vec<&SExpr> = levels.iter().flatten().collect();
        let source_commands = if self.quantified {
            binding::projection::verify(&self.levels, levels, &self.global_names, control)?
        } else {
            self.levels.iter().flatten().collect()
        };
        if let Some(mode) = self.datatype {
            return match datatype::solve(&commands, mode, control) {
                Ok(printed) => Ok(Ok((printed, Vec::new()))),
                Err(reason) => {
                    let level = datatype_subset::unsat(
                        &commands,
                        control,
                        matches!(mode, datatype::Mode::Real),
                        matches!(mode, datatype::Mode::BitVector),
                        matches!(mode, datatype::Mode::Nonlinear),
                    )
                    .or_else(|| datatype::refutation(&commands, mode, control));
                    level.map_or(Err(reason.into()), |level| Ok(Err(level)))
                }
            };
        }
        if let Some(logic) = self.mixed {
            if let Ok(native) = mixed::native(&commands, logic, control) {
                if let Ok(printed) = &native {
                    if self.real {
                        judge::judge(&commands, printed)
                            .map_err(|r| format!("model refused by the judge: {r}"))?;
                    }
                }
                return Ok(native.map(|printed| (printed, Vec::new())));
            }
            control.poll().map_err(|e| format!("{e:?}"))?;
        }
        let read = if self.quantified {
            // Reachable definitions can change even when their parent level is unchanged.
            term::ReadCache::with_boolean_arguments(self.real).read(levels)
        } else {
            self.read_cache.read(levels)
        };
        let mut script = match read {
            Ok(script) => script,
            Err(reason) => {
                let declared_sorts = commands.iter().any(|command| {
                    term::list(command).is_some_and(|items| {
                        items.first().and_then(term::reserved) == Some("declare-sort")
                    })
                });
                if !self.quantified && !self.nonlinear && self.mixed.is_none() && declared_sorts {
                    if let Ok(model) = datatype::free_sort_model(&commands, self.real, control) {
                        return Ok(Ok(model));
                    }
                }
                return Err(format!("not read: {reason}").into());
            }
        };
        #[cfg(test)]
        binding::tamper::apply(&mut script);
        if let Some(reuse) = &mut self.incremental {
            let parents = usize::from(self.levels.len() > 1);
            reuse.retain_scope(
                &self.scope_generations[..parents],
                if parents == 0 {
                    0
                } else {
                    self.root_assertions
                },
            );
        }
        if self.incremental.is_some() {
            // Several omitted roots can repay the additional printed-model read.
            let screened_commands = (!control.has_work_slice()
                && !self.quantified
                && self.root_assertions > 1
                && script.roots.len() > self.root_assertions
                && self.model_screening.iter().all(|enabled| *enabled))
            .then(|| model_screen::commands(&commands, self.levels[0].len()));
            let accepted = {
                let mut accepted = None;
                for (age, proposal) in [
                    self.previous_model.as_ref(),
                    self.earlier_model.as_ref(),
                    self.oldest_model.as_ref(),
                ]
                .into_iter()
                .enumerate()
                {
                    let Some(candidate) = proposal.and_then(|proposal| proposal.candidate(&script))
                    else {
                        continue;
                    };
                    control
                        .poll()
                        .map_err(|stop| format!("stopped: {stop:?}"))?;
                    let Ok(printed) = model::print(&script, candidate.as_ref()) else {
                        continue;
                    };
                    if let Some(screened) = &screened_commands {
                        let rejected = judge::judge(screened, &printed).is_err();
                        control
                            .poll()
                            .map_err(|stop| format!("stopped: {stop:?}"))?;
                        if rejected {
                            continue;
                        }
                    }
                    if let Ok(model) =
                        self.accept_printed_model(&script, &commands, candidate.as_ref(), printed)
                    {
                        control
                            .poll()
                            .map_err(|stop| format!("stopped: {stop:?}"))?;
                        accepted = Some((age, model));
                        break;
                    }
                }
                accepted
            };
            if let Some((age, model)) = accepted {
                if age == 2 {
                    std::mem::swap(&mut self.earlier_model, &mut self.oldest_model);
                }
                if age != 0 {
                    std::mem::swap(&mut self.previous_model, &mut self.earlier_model);
                }
                return Ok(Ok(model));
            }
        }
        if self.mixed.is_some() {
            let model = match mixed::solve(&script, &self.levels, self.real, control)? {
                Ok(model) => model,
                Err(receipt) => {
                    let level = receipt
                        .level(&self.levels, control)
                        .ok_or_else(|| "stale mixed receipt".to_owned())?;
                    self.mixed_receipt = Some(receipt);
                    return Ok(Err(level));
                }
            };
            let printed = model::print(&script, &model)?;
            judge::judge(&commands, &printed)
                .map_err(|r| format!("model refused by the judge: {r}"))?;
            return Ok(Ok((printed, Vec::new())));
        }
        if !self.real && !self.cores && !self.quantified {
            let conflict = finite_domain::cases::refute(&script, required, control).or_else(|| {
                self.nonlinear
                    .then(|| array_slice::refute(&script, required, control))
                    .flatten()
            });
            if let Some(level) = conflict {
                binding::bind(&source_commands, &script, false, control)
                    .map_err(|reason| format!("source binding: {reason}"))?;
                return Ok(Err(level));
            }
            let accept = |model| self.accept_model(&script, &commands, model).ok();
            if let Some(checked) =
                array_model::propagate::candidate(&script, control).and_then(accept)
            {
                return Ok(Ok(checked));
            }
            if self.nonlinear {
                if let Some(checked) = array_model::zero_candidate(&script, required, control)
                    .and_then(accept)
                    .or_else(|| {
                        array_model::candidate(&commands, &script, required, control)
                            .and_then(accept)
                    })
                {
                    return Ok(Ok(checked));
                }
            } else if let Some(checked) =
                array_model::updates::candidate(&script, required, control).and_then(accept)
            {
                return Ok(Ok(checked));
            }
        }
        if self.nonlinear && !self.real && !self.cores {
            if let Some(level) = refine::division_refutation(&mut script, required, control) {
                binding::bind(&source_commands, &script, false, control)
                    .map_err(|reason| format!("source binding: {reason}"))?;
                return Ok(Err(level));
            }
        }
        let predicate = (self.nonlinear && !self.cores)
            .then(|| refine::combination::predicate_candidate(&source_commands, &script, control))
            .flatten();
        let candidate = predicate.or_else(|| {
            affine_model::candidate(
                &source_commands,
                &script,
                self.real,
                self.nonlinear,
                required,
                control,
            )
        });
        let proposed = candidate.or_else(|| {
            modulo_model::candidate(
                &source_commands,
                &script,
                self.real,
                self.nonlinear,
                required,
                control,
            )
        });
        let outcome = if let Some(candidate) = proposed {
            refine::Outcome::Sat(candidate)
        } else if boolean_arguments::needed(&script) {
            binding::bind(&source_commands, &script, self.real, control)
                .map_err(|reason| format!("source binding: {reason}"))?;
            boolean_arguments::solve(
                &source_commands,
                &script,
                self.real,
                self.nonlinear,
                required,
                control,
            )?
        } else {
            let candidate = self
                .integer_difference
                .then(|| finite_domain::candidate(&script, control))
                .flatten();
            if candidate.is_none() && self.integer_difference {
                let refutation = if self.cores {
                    refine::refute_core(&script, control)
                } else {
                    refine::refute(&script, control)
                }
                .map_err(|reason| DecisionFailure::refutation(reason, control))?;
                if let Some(refutation) = refutation {
                    if !refutation.current(control) {
                        return Err(DecisionFailure::refutation(
                            "missing current Full UFIDL receipt".into(),
                            control,
                        ));
                    }
                    binding::bind(&source_commands, &script, self.real, control)
                        .map_err(|reason| format!("source binding: {reason}"))?;
                    self.native = Some(refutation);
                    return Ok(Err(UnsatEvidenceLevel::Full));
                }
            }
            let mut prior = None;
            if candidate.is_none()
                && self.combine
                && !self.cores
                && refine::combination::eligible(&script)
            {
                let original = script.clone();
                let size = script.arena.len().max(1);
                let first = Rc::new(head_control(control, head_budget.min(size)));
                let outcome =
                    refine::solve(&mut script, self.real, self.nonlinear, required, &first);
                if matches!(outcome, refine::Outcome::Unknown(_)) {
                    script = original;
                    if control.poll().is_ok() {
                        let combined = Rc::new(combination_control(
                            control,
                            size.saturating_pow(3).saturating_mul(2),
                        ));
                        let result = match self.combination_preparation.as_mut() {
                            Some(preparation) => refine::combination::solve_reusing(
                                &mut script,
                                &combined,
                                preparation,
                            ),
                            None => refine::combination::solve(&mut script, &combined),
                        };
                        match result {
                            Ok(refine::combination::Candidate::Sat(model)) => {
                                if let Ok(accepted) = self.accept_model(&script, &commands, &model)
                                {
                                    return Ok(Ok(accepted));
                                }
                            }
                            Ok(refine::combination::Candidate::Refutation(records)) => {
                                if let Some(level) = replay_candidate(
                                    &mut script,
                                    &source_commands,
                                    &records,
                                    self.real,
                                    &combined,
                                ) {
                                    if level.satisfies(required) {
                                        return Ok(Err(level));
                                    }
                                }
                            }
                            Err(_) => {}
                        }
                    }
                } else {
                    prior = Some(outcome);
                }
            }
            prior.unwrap_or_else(|| {
                candidate.map(refine::Outcome::Sat).unwrap_or_else(|| {
                    match self.incremental.as_mut() {
                        Some(reuse) => refine::solve_reusing(
                            &mut script,
                            self.real,
                            self.nonlinear,
                            required,
                            control,
                            reuse,
                        ),
                        None => {
                            refine::solve(&mut script, self.real, self.nonlinear, required, control)
                        }
                    }
                })
            })
        };
        let model = match outcome {
            refine::Outcome::Sat(model) => model,
            refine::Outcome::Unsat(level) => {
                binding::bind(&source_commands, &script, self.real, control)
                    .map_err(|reason| format!("source binding: {reason}"))?;
                if let Some(reuse) = &mut self.incremental {
                    reuse.commit(script);
                }
                return Ok(Err(level));
            }
            refine::Outcome::Unknown(reason) => return Err(reason.into()),
        };
        let accepted = self.accept_model(&script, &commands, &model)?;
        if let Some(reuse) = &mut self.incremental {
            self.oldest_model = self.earlier_model.take();
            self.earlier_model = self
                .previous_model
                .replace(model::Proposal::new(&script, model));
            reuse.commit(script);
        }
        Ok(Ok(accepted))
    }

    fn accept_model(
        &self,
        script: &term::Script,
        commands: &[&SExpr],
        model: impl std::borrow::Borrow<model::Model>,
    ) -> Result<PrintedModel, DecisionFailure> {
        let model = model.borrow();
        let printed = model::print(script, model)?;
        self.accept_printed_model(script, commands, model, printed)
    }

    fn accept_printed_model(
        &self,
        script: &term::Script,
        commands: &[&SExpr],
        model: &model::Model,
        printed: String,
    ) -> Result<PrintedModel, DecisionFailure> {
        judge::judge(commands, &printed).map_err(|r| format!("model refused by the judge: {r}"))?;
        let mut values = Vec::new();
        for (name, sort) in &script.constants {
            values.push((
                name.clone(),
                model::print_value(&model.constants[name], sort)?,
            ));
        }
        Ok((printed, values))
    }

    pub(super) fn check_at(
        &mut self,
        control: Rc<CheckControl>,
        required: UnsatEvidenceLevel,
    ) -> Result<Decision, String> {
        self.invalidate();
        match self.decide(&control, required) {
            Ok(Ok(model)) => {
                self.model = Some(model);
                Ok(Decision::Sat)
            }
            Ok(Err(level)) => {
                if !level.satisfies(required) {
                    return self.failed_decision(
                        "native refutation below required evidence level"
                            .to_string()
                            .into(),
                    );
                }
                let current = match &self.mixed_receipt {
                    Some(receipt) => receipt.level(&self.levels, &control) == Some(level),
                    None => {
                        level != UnsatEvidenceLevel::Full
                            || self
                                .native
                                .as_ref()
                                .is_some_and(|receipt| receipt.current(&control))
                    }
                };
                if !current {
                    return self.failed_decision(DecisionFailure::refutation(
                        "missing current Full UFIDL receipt".into(),
                        &control,
                    ));
                }
                self.unsat_level = Some(level);
                self.checked_elapsed = control.elapsed();
                Ok(Decision::Unsat)
            }
            Err(DecisionFailure::LiveQuantifier) => {
                #[cfg(feature = "certify")]
                if self
                    .equality_logic
                    .is_some_and(|logic| equality_fallback::refuted(logic, &self.levels, &control))
                {
                    self.checked_elapsed = control.elapsed();
                    return Ok(Decision::Unsat);
                }
                self.failed_decision(DecisionFailure::LiveQuantifier)
            }
            Err(failure) => self.failed_decision(failure),
        }
    }

    fn failed_decision(&mut self, failure: DecisionFailure) -> Result<Decision, String> {
        self.invalidate();
        match failure {
            DecisionFailure::LiveQuantifier => {
                self.reason = Some("a live quantifier".into());
                Ok(Decision::Unknown)
            }
            DecisionFailure::Incomplete(reason) => {
                self.reason = Some(reason);
                Ok(Decision::Unknown)
            }
            DecisionFailure::Refutation(reason) => Err(reason),
        }
    }
    fn datatype_core(
        &self,
        limits: &crate::query::CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>, String>> {
        let mode = self.datatype?;
        if self.unsat_level.is_none() {
            return Some(Err("no current unsat check".into()));
        }
        #[allow(clippy::disallowed_methods, reason = "R B360")]
        let started = Instant::now();
        let forms: Vec<_> = self.levels.iter().flatten().cloned().collect();
        let names = named_core::names(&forms);
        let mut seen = std::collections::HashSet::new();
        if names.entries.iter().any(|(_, name)| !seen.insert(name)) {
            return Some(Err("duplicate assertion names in a core".into()));
        }
        let replay = |kept: &[bool], control: Rc<CheckControl>| {
            let refs = named_core::selected(&forms, &names, kept);
            let replayed = datatype_subset::unsat(
                &refs,
                &control,
                matches!(mode, datatype::Mode::Real),
                matches!(mode, datatype::Mode::BitVector),
                matches!(mode, datatype::Mode::Nonlinear),
            )
            .or_else(|| datatype::refutation(&refs, mode, &control));
            if replayed.is_some() && control.poll().is_ok() {
                named_core::Probe::CheckedUnsat
            } else {
                named_core::Probe::Inconclusive
            }
        };
        let all = vec![true; names.entries.len()];
        #[allow(clippy::disallowed_methods, reason = "R B361")]
        let remaining = || CheckLimits {
            timeout: limits
                .timeout
                .map(|budget| budget.saturating_sub(started.elapsed())),
            ..limits.clone()
        };
        let reduced = self.minimize_datatype_core.then(|| {
            named_core::release(
                &names,
                all.clone(),
                &remaining(),
                runtime.clone(),
                |kept, control, _| replay(kept, control),
            )
        });
        let kept = match reduced.flatten() {
            Some(kept) => kept,
            None => {
                let control = Rc::new(CheckControl::with_runtime(&remaining(), runtime));
                if replay(&all, control) != named_core::Probe::CheckedUnsat {
                    return Some(Err(
                        "the original core did not replay with checked evidence".into(),
                    ));
                }
                all
            }
        };
        Some(Ok(names
            .entries
            .into_iter()
            .zip(kept)
            .filter_map(|((_, name), keep)| keep.then_some(name))
            .collect()))
    }
}

impl ScriptDriver for Driver {
    fn set_combination_preparation(&mut self, enabled: bool) {
        if enabled && self.combine && !self.cores {
            self.combination_preparation
                .get_or_insert_with(refine::combination::Preparation::new);
        } else {
            self.combination_preparation = None;
        }
    }

    fn set_incremental_reuse(&mut self, enabled: bool) {
        if enabled {
            if self.incremental.is_none() {
                self.model_screening = self
                    .levels
                    .iter()
                    .map(|level| level.iter().all(model_screen::can_screen))
                    .collect();
            }
            self.incremental.get_or_insert_with(refine::Reuse::new);
        } else {
            self.incremental = None;
            self.previous_model = None;
            self.earlier_model = None;
            self.oldest_model = None;
        }
    }
    #[cfg(not(feature = "certify"))]
    fn uses_integer_join(&self) -> bool {
        true
    }

    fn refute(
        &self,
        source: &crate::query::QuerySnapshot,
        control: &Rc<CheckControl>,
    ) -> Option<UnsatEvidenceLevel> {
        if !matches!(self.datatype, Some(datatype::Mode::BitVector)) {
            return None;
        }
        let commands = self.levels.iter().flatten().collect::<Vec<_>>();
        datatype::native_refutation(&commands, source, control)
    }

    fn invalidate_refutation(&mut self) {
        self.native = None;
        self.unsat_level = None;
        self.mixed_receipt = None;
        self.checked_elapsed = Duration::ZERO;
    }

    fn global_command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.command(form, control)?;
        if self.levels.len() > 1 {
            let command = self
                .levels
                .last_mut()
                .expect("a current level")
                .pop()
                .expect("a command was just read");
            if self.incremental.is_some() {
                self.model_screening[0] &= model_screen::can_screen(&command);
            }
            self.levels[0].push(command);
            if matches!(super::head(form), Some(("assert", _))) {
                self.root_assertions += 1;
            }
            self.scope_generations[0] = Rc::new(());
            self.read_cache.invalidate(0);
        }
        if self.quantified && matches!(super::head(form), Some(("assert", _))) {
            self.global_names.insert(self.levels[0].len() - 1);
        }
        Ok(())
    }

    /// Keeps the command; the check reads the script, and refuses what it does not read.
    fn command(&mut self, form: Node<'_>, _: &CheckControl) -> Result<(), String> {
        self.native = None;
        self.mixed_receipt = None;
        self.unsat_level = None;
        self.checked_elapsed = Duration::ZERO;
        let command = form.to_sexpr();
        if let Some(items) = term::list(&command) {
            if !self.defer_sort_checks
                && self.mixed.is_none()
                && self.datatype.is_none()
                && matches!(term::atom(&items[0]), Some("define-sort" | "declare-sort"))
            {
                let mut aliases = sort::Aliases::default();
                for previous in self
                    .levels
                    .iter()
                    .flatten()
                    .chain(std::iter::once(&command))
                {
                    if let Some(items) = term::list(previous) {
                        match term::atom(&items[0]) {
                            Some("define-sort") => {
                                aliases.define(items, self.real)?;
                            }
                            Some("declare-sort") => aliases.declare(items)?,
                            _ => {}
                        }
                    }
                }
            }
        }
        self.invalidate();
        self.read_cache.invalidate(self.levels.len() - 1);
        *self.scope_generations.last_mut().expect("a current scope") = Rc::new(());
        if self.incremental.is_some() {
            *self.model_screening.last_mut().expect("a current scope") &=
                model_screen::can_screen(&command);
        }
        self.levels
            .last_mut()
            .expect("the first level is never popped")
            .push(command);
        if self.levels.len() == 1 && matches!(super::head(form), Some(("assert", _))) {
            self.root_assertions += 1;
        }
        Ok(())
    }

    fn push(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.invalidate();
        Some(match levels {
            Some(levels) => {
                self.levels
                    .extend(std::iter::repeat_with(Vec::new).take(levels));
                self.scope_generations
                    .extend((0..levels).map(|_| Rc::new(())));
                self.model_screening.resize(self.levels.len(), true);
                Ok(())
            }
            None => Err("push needs a numeral".into()),
        })
    }

    fn pop(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        self.invalidate();
        Some(match levels {
            Some(levels) if levels < self.levels.len() => {
                self.levels.truncate(self.levels.len() - levels);
                self.scope_generations.truncate(self.levels.len());
                self.model_screening.truncate(self.levels.len());
                self.read_cache.invalidate(self.levels.len());
                Ok(())
            }
            Some(_) => Err("pop of more levels than are open".into()),
            None => Err("pop needs a numeral".into()),
        })
    }

    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String> {
        let encoded_core = self.cores
            && self.integer_difference
            && self
                .read_cache
                .read(&self.levels)
                .is_ok_and(|script| boolean_arguments::needed(&script));
        let required = if self.cores && self.integer_difference && !encoded_core {
            UnsatEvidenceLevel::Full
        } else {
            REQUIRED_UNSAT_LEVEL
        };
        self.check_at(control, required)
    }

    fn core(&mut self, limits: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        self.datatype_core(limits, None)
    }

    fn core_with_runtime(
        &mut self,
        limits: &CheckLimits,
        runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>, String>> {
        if self.datatype.is_some() {
            return self.datatype_core(limits, runtime);
        }
        if !self.cores {
            return None;
        }
        Some(self.release_core(limits, runtime))
    }

    fn serves_models(&self) -> bool {
        true
    }

    fn has_model(&self) -> bool {
        self.model.is_some()
    }

    fn model(&self, _: &CheckControl) -> Result<String, String> {
        Ok(self.model.as_ref().ok_or("no current sat model")?.0.clone())
    }

    /// The value of each term that names a constant of the model; any other term is refused.
    fn values(&self, terms: &[Node<'_>], control: &CheckControl) -> Result<Vec<String>, String> {
        let (printed, constants) = self.model.as_ref().ok_or("no current sat model")?;
        if self.datatype.is_some() {
            let commands: Vec<_> = self.levels.iter().flatten().collect();
            return datatype::values(&commands, printed, terms, control);
        }
        if self.mixed.is_some() {
            let commands: Vec<&SExpr> = self.levels.iter().flatten().collect();
            return judge::values(&commands, printed, terms, self.real);
        }
        terms
            .iter()
            .map(|term| {
                let name = match term.kind() {
                    NodeKind::Atom(token)
                        if matches!(
                            token.kind(),
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                        ) =>
                    {
                        token.text()
                    }
                    _ => return Err("get-value reads constants of the model only".to_owned()),
                };
                constants
                    .iter()
                    .find(|(constant, _)| constant == name)
                    .map(|(_, value)| value.clone())
                    .ok_or_else(|| format!("{name} is not a constant of the model"))
            })
            .collect()
    }
}

#[cfg(test)]
#[path = "ufla_sort_tests.rs"]
mod sort_tests;
#[cfg(test)]
#[path = "ufla_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "ufla/model_reuse_tests.rs"]
mod model_reuse_tests;
#[cfg(test)]
#[path = "ufla_unsat_tests.rs"]
mod unsat_tests;

#[cfg(test)]
#[path = "ufla/file_tests.rs"]
mod file_tests;

#[cfg(test)]
#[path = "ufla_read_tests.rs"]
mod read_tests;

#[cfg(test)]
#[path = "ufla/nonlinear_tests.rs"]
mod nonlinear_tests;

#[cfg(test)]
#[path = "ufla/core_tests.rs"]
mod core_tests;

#[cfg(test)]
mod native_tests {
    include!("ufla/native_tests.rs");

    #[test]
    fn native_driver_preserves_parent_memory_stop() {
        use crate::check_control::{ResourceKind, StopReason};
        let mut driver = Driver::new("QF_BVLRA").unwrap();
        commands(&mut driver, "(declare-const p Bool)(assert p)").unwrap();
        let control = control();
        let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
        assert_eq!(control.exhaust(ResourceKind::Memory), Err(reason));
        assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unknown);
        assert_eq!(control.poll(), Err(reason));
        assert_eq!(driver.unsat_level(), None);
        assert!(!driver.has_model());
    }

    #[test]
    fn native_singleton_contradiction_has_full_authority_and_replays_all_names() {
        let mut driver = driver(SINGLETONS);
        full(&mut driver);
        assert_eq!(core(&mut driver).unwrap(), vec!["zero", "one"]);
    }
}
