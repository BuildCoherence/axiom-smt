//! Script routes: logic families the command line answers by handing the whole script to a
//! family driver instead of the Session.
//!
//! `(set-logic L)` in start mode opens the route when a driver serves `L`. From then on the route
//! takes the commands whose meaning depends on the logic: declarations, definitions and
//! assertions go to the driver, `push` and `pop` go to a driver that keeps assertion levels,
//! `check-sat` asks the driver for a status, `get-model` and `get-value` read the model of a SAT
//! status from a driver that serves models, `get-unsat-core` reads the core of an enabled family,
//! and the commands the route does not provide (proofs, assumptions, the assertion stack of a
//! driver without levels, the model of a driver without models, the core of a driver without
//! cores) are refused by name. Options, information, `echo`, `exit`
//! and `reset` stay with the ordinary
//! protocol; any other command is refused, so no declaration reaches the Session unseen by the
//! driver. Enabled certify arithmetic cores replay selected sources through their checked lane.
//! A family joins the route by adding its driver to [`driver`].

use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::query::{CheckLimits, ProofMode};
use crate::reader::{Node, NodeKind, SExpr, SExprKind, Syntax, Token, TokenKind};
use crate::session::{CheckStatus, UnknownReason};
use arithmetic::RewriteSession;

mod arithmetic;
mod datatype;
#[cfg_attr(
    not(feature = "certify"),
    allow(
        dead_code,
        reason = "Equality abstraction is admitted only in certify builds."
    )
)]
mod equality;
mod fp;
mod named_core;
#[doc(hidden)]
pub use named_core::probe_budget as core_probe_budget;
mod string;
mod ufla;
pub(crate) use ufla::model_values as scalar_model_values;

/// What a family driver decided for the script so far.
#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
pub(crate) enum Decision {
    Sat,
    Unsat,
    Unknown,
}

/// A logic family answered over whole scripts.
pub(crate) trait ScriptDriver {
    #[cfg(not(feature = "certify"))]
    fn uses_integer_join(&self) -> bool {
        false
    }

    fn invalidate_refutation(&mut self) {}

    fn set_ground_checks(&mut self, _enabled: bool) {}

    fn set_nonlinear_continuation(&mut self, _enabled: bool) {}

    fn set_incremental_reuse(&mut self, _enabled: bool) {}

    fn set_combination_preparation(&mut self, _enabled: bool) {}

    /// Reads one declaration, definition or assertion; an error names why the command is refused.
    fn command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String>;

    fn validate_command(&self, _form: Node<'_>, _control: &CheckControl) -> Result<(), String> {
        Ok(())
    }

    fn global_command(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        self.command(form, control)
    }

    /// Opens `levels` assertion levels (`None`: the numeral is missing); `None` when the family
    /// keeps no assertion levels.
    fn push(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        let _ = levels;
        None
    }

    /// Closes the last `levels` assertion levels (`None`: the numeral is missing); `None` when the
    /// family keeps no assertion levels.
    fn pop(&mut self, levels: Option<usize>) -> Option<Result<(), String>> {
        let _ = levels;
        None
    }

    /// Decides the script read so far; an error is an internal error of the check.
    fn check(&mut self, control: Rc<CheckControl>) -> Result<Decision, String>;

    fn check_assuming(
        &mut self,
        _form: Node<'_>,
        _control: Rc<CheckControl>,
    ) -> Option<Result<Decision, String>> {
        None
    }

    /// Refutes the original sources without proposing a model.
    fn refute(
        &self,
        _source: &crate::query::QuerySnapshot,
        _control: &Rc<CheckControl>,
    ) -> Option<crate::certify::UnsatEvidenceLevel> {
        None
    }

    /// Whether the family prints the model of a SAT status.
    fn serves_models(&self) -> bool {
        false
    }

    /// Whether the last check's model still stands: no command was read since its SAT.
    fn has_model(&self) -> bool {
        false
    }

    /// The `get-model` text of the last check's model; an error is an internal error.
    fn model(&self, _control: &CheckControl) -> Result<String, String> {
        Err("no current sat model".into())
    }

    /// The values of `terms` on the last check's model, as `get-value` prints them; an error
    /// names why the request is refused.
    fn values(&self, _terms: &[Node<'_>], _control: &CheckControl) -> Result<Vec<String>, String> {
        Err("no current sat model".into())
    }

    fn core(&mut self, _limits: &CheckLimits) -> Option<Result<Vec<String>, String>> {
        None
    }

    fn core_with_runtime(
        &mut self,
        limits: &CheckLimits,
        _runtime: Option<crate::__runtime::RuntimeResources>,
    ) -> Option<Result<Vec<String>, String>> {
        self.core(limits)
    }
}

fn native_bit_vector_logic(logic: &str) -> bool {
    matches!(logic, "QF_UFBV" | "QF_AUFBV")
}

/// The logic whose native prefix hands the script to the FP route's nested array flattening.
const NESTED_ARRAY_LOGIC: &str = "QF_ABV";

/// The driver serving `logic`, if a family answers it.
fn driver(logic: &str) -> Option<Box<dyn ScriptDriver>> {
    #[cfg(feature = "certify")]
    if let Some(equality) = equality::Driver::new(logic) {
        return Some(match ufla::Driver::new(logic) {
            Some(driver) => Box::new(driver) as Box<dyn ScriptDriver>,
            None => Box::new(equality),
        });
    }
    match logic {
        "QF_UFBV" | "QF_AUFBV" => {
            ufla::Driver::new("QF_UFBVDT").map(|driver| Box::new(driver) as Box<dyn ScriptDriver>)
        }
        "BVFPLRA" | "FPLRA" => Some(Box::new(fp::Driver::with_quantifiers(true))),
        "ABVFP" | "BVFP" | "FP" => Some(Box::new(fp::Driver::with_quantifiers(false))),
        "QF_FPLRA" | "QF_BVFPLRA" | "QF_ABVFPLRA" | "QF_UFFPDTNIRA" => {
            Some(Box::new(fp::Driver::with_reals()))
        }
        // Bit-vector array scripts stay native unless they mention nested arrays.
        "QF_FP" | "QF_BVFP" | "QF_ABVFP" | "QF_UFFP" | "QF_AUFBVFP" | NESTED_ARRAY_LOGIC => {
            Some(Box::new(fp::Driver::default()))
        }
        "QF_DT" | "QF_UFDT" => Some(Box::new(datatype::Driver::default())),
        "QF_S" | "QF_SLIA" | "QF_SNIA" => Some(Box::new(string::Driver::default())),
        "QF_UFLRA" | "QF_UFLIA" | "QF_UFIDL" | "QF_AUFLIA" | "QF_ALIA" | "QF_UFNIA"
        | "QF_UFNRA" | "QF_ANIA" | "QF_AUFNIA" | "QF_UFBVLIA" | "QF_AUFBVLIA" | "QF_AUFBVNIA"
        | "QF_BVLRA" | "ALIA" | "ANIA" | "UFNIA" | "AUFNIRA" | "UFNRA" => {
            ufla::Driver::with_combination(logic)
                .map(|driver| Box::new(driver) as Box<dyn ScriptDriver>)
        }
        "QF_LIRA" | "QF_NIRA" | "QF_UFDTLIA" | "QF_UFDTLIRA" | "QF_UFDTNIA" | "QF_UFBVDT"
        | "UFDTNIA" => {
            ufla::Driver::new(logic).map(|driver| Box::new(driver) as Box<dyn ScriptDriver>)
        }
        _ => arithmetic::Driver::new(logic).map(|driver| Box::new(driver) as Box<dyn ScriptDriver>),
    }
}

fn core_driver(
    logic: &str,
    cores: bool,
    rewrite: Option<Rc<RewriteSession>>,
) -> Option<Box<dyn ScriptDriver>> {
    if cores {
        #[cfg(feature = "certify")]
        if logic == "UFDT" {
            return equality::Driver::with_cores(logic)
                .map(|driver| Box::new(driver) as Box<dyn ScriptDriver>);
        }
        if let Some(driver) = string::Driver::with_cores(logic) {
            return Some(Box::new(driver));
        }
        if let Some(driver) = ufla::Driver::with_cores(logic) {
            return Some(Box::new(driver));
        }
        #[cfg(feature = "certify")]
        if let Some(driver) =
            equality::Driver::new(logic).filter(|_| ufla::Driver::new(logic).is_some())
        {
            return Some(Box::new(driver));
        }
        if matches!(logic, "QF_DT" | "QF_UFDT") {
            return Some(Box::new(datatype::Driver::with_cores()));
        }
        if let Some(driver) = arithmetic::Driver::with_cores(logic) {
            return Some(Box::new(driver));
        }
    }
    if !cores && matches!(logic, "QF_LIA" | "QF_IDL" | "QF_NIA") {
        return arithmetic::Driver::with_rewrite(logic, rewrite)
            .map(|driver| Box::new(driver) as Box<dyn ScriptDriver>);
    }
    driver(logic)
}

/// An open route: the logic, its driver and the status of the last check.
pub struct ScriptRoute {
    logic: String,
    driver: Box<dyn ScriptDriver>,
    last: Option<CheckStatus>,
    state: RouteState,
}

#[derive(Default)]
struct RouteState {
    rewrite: Option<Rc<RewriteSession>>,
    #[cfg(not(feature = "certify"))]
    difference: Option<crate::check_control::DifferenceSession>,
    native_prefix: bool,
    cores: bool,
    core: Option<Result<Vec<String>, String>>,
    global_declarations: bool,
    globals: Vec<SExpr>,
    uncertain: bool,
    depth: usize,
    pending_names: Vec<(usize, SExpr)>,
}

#[cfg(not(feature = "certify"))]
impl RouteState {
    fn difference_control(&self, control: Rc<CheckControl>) -> Rc<CheckControl> {
        match &self.difference {
            Some(session) => session.begin(control),
            None => control,
        }
    }

    fn finish_difference(&mut self, control: &CheckControl) {
        if let Some(session) = &mut self.difference {
            session.finish(control);
        }
    }
}

pub fn set_global_declarations(route: &mut Option<ScriptRoute>, enabled: bool) {
    if let Some(open) = route {
        open.state.global_declarations = enabled;
    }
}

pub fn set_ground_checks(route: &mut Option<ScriptRoute>, enabled: bool) {
    if let Some(open) = route {
        open.driver.set_ground_checks(enabled);
    }
}

pub fn set_nonlinear_continuation(route: &mut Option<ScriptRoute>, enabled: bool) {
    if let Some(open) = route {
        open.driver.set_nonlinear_continuation(enabled);
    }
}

#[doc(hidden)]
pub fn set_incremental_reuse(route: &mut Option<ScriptRoute>, enabled: bool) {
    if let Some(open) = route {
        if matches!(open.logic.as_str(), "QF_AUFLIA" | "QF_ALIA") {
            open.driver.set_incremental_reuse(enabled);
        } else if matches!(open.logic.as_str(), "QF_UFLIA" | "QF_UFLRA") {
            open.driver.set_combination_preparation(enabled);
        }
    }
}

/// Marks saved prefix state incomplete after a native mutation fails.
pub fn native_rejected(route: &mut Option<ScriptRoute>, form: Node<'_>) {
    if changes_assertions(form) || matches!(head(form), Some(("push" | "pop", _))) {
        if let Some(open) = route {
            if open.state.native_prefix {
                open.state.uncertain = true;
            }
        }
    }
}

/// Clears a shadowed result after an accepted native check or mutation.
pub fn native_accepted(route: &mut Option<ScriptRoute>, form: Node<'_>, changed: bool) {
    let Some(open) = route else {
        return;
    };
    if native_bit_vector_logic(&open.logic)
        && (changed || matches!(head(form), Some(("check-sat" | "check-sat-assuming", _))))
    {
        open.last = None;
    }
}

/// Whether a native prefix has a live declared scalar sort outside the native BV language.
#[doc(hidden)]
pub fn needs_native_refutation(
    route: &Option<ScriptRoute>,
    source: &crate::query::QuerySnapshot,
) -> bool {
    let Some(open) = route else {
        return false;
    };
    native_bit_vector_logic(&open.logic)
        && !open.state.uncertain
        && source.live_sorts().any(|(sort, _)| {
            matches!(
                source.sort_descriptor(sort),
                Some(crate::term::SortDescriptor::Uninterpreted(_))
            ) && !source
                .captured_arrays()
                .iter()
                .any(|array| array.roles.array == sort)
        })
}

/// Checks state projections after an undecided native bit-vector check.
#[doc(hidden)]
pub fn refute_native_prefix(
    route: &mut Option<ScriptRoute>,
    source: Option<&crate::query::QuerySnapshot>,
    limits: &CheckLimits,
    elapsed: std::time::Duration,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> bool {
    let Some(source) = source else {
        return false;
    };
    if !needs_native_refutation(route, source) {
        return false;
    }
    let open = route.as_mut().expect("an admitted native prefix");
    let mut limits = limits.clone();
    limits.timeout = limits.timeout.map(|budget| budget.saturating_sub(elapsed));
    let control = Rc::new(CheckControl::with_runtime(&limits, runtime));
    if open.driver.refute(source, &control).is_none() {
        return false;
    }
    open.last = Some(CheckStatus::Unsat);
    true
}

pub fn changes_assertions(form: Node<'_>) -> bool {
    head(form).is_some_and(|(name, _)| {
        name.starts_with("declare-")
            || name.starts_with("define-")
            || matches!(name, "assert" | "reset" | "reset-assertions")
    })
}

// A tautology keeps inline definitions without retaining their asserting constraint.
fn named_definitions(form: Node<'_>) -> Option<SExpr> {
    let mut pending = vec![form];
    let mut named = false;
    while let Some(node) = pending.pop() {
        match node.kind() {
            NodeKind::List(items) => pending.extend(items.iter()),
            NodeKind::Atom(token) => {
                named |= token.kind() == TokenKind::Keyword && token.text() == ":named"
            }
        }
    }
    if !named {
        return None;
    }
    let mut command = form.to_sexpr();
    let SExprKind::List(items) = &mut command.kind else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let formula = items.pop().expect("an assertion term");
    let atom = |text: &str| SExpr {
        span: formula.span.clone(),
        kind: SExprKind::Atom(Token {
            kind: TokenKind::SimpleSymbol,
            text: text.to_owned(),
            span: formula.span.clone(),
        }),
    };
    let or = atom("or");
    let truth = atom("true");
    items.push(SExpr {
        span: formula.span.clone(),
        kind: SExprKind::List(vec![or, truth, formula]),
    });
    Some(command)
}

/// The protocol's answer to a command the route took.
#[derive(Debug, Eq, PartialEq)]
pub enum Reply {
    /// The command was accepted.
    Success,
    /// A check answered.
    Status(CheckStatus),
    /// A check failed; no status is published, and the next check reads the script again.
    Internal(String),
    /// The command is refused by name.
    Refused(String),
    /// `(get-info :reason-unknown)`: the status of the last check, if any.
    ReasonUnknown(Option<CheckStatus>),
    /// `get-model`: the model's definitions.
    Model(String),
    /// `get-value`: the value of each requested term, in order.
    Values(Vec<String>),
    Core(Vec<String>),
}

/// The commands the route refuses once open, unless an enabled family operation handles them
/// first: beyond a SAT model, it publishes statuses only (`push` and `pop` only for a driver
/// without assertion levels, `get-model` and `get-value` only for a driver without models).
const REFUSED: &[&str] = &[
    "check-sat-assuming",
    "push",
    "pop",
    "reset-assertions",
    "get-model",
    "get-value",
    "get-assignment",
    "get-assertions",
    "get-proof",
    "get-unsat-core",
    "get-unsat-assumptions",
];

/// The commands answered from the model of a SAT status.
const MODEL: &[&str] = &["get-model", "get-value"];

/// Whether `form` reads the model, which needs `:produce-models`.
pub fn reads_model(form: Node<'_>) -> bool {
    matches!(head(form), Some((name, _)) if MODEL.contains(&name))
}

/// Whether the open route's family prints the model of a SAT status.
pub fn serves_models(route: &Option<ScriptRoute>) -> bool {
    route
        .as_ref()
        .is_some_and(|open| open.driver.serves_models())
}

/// The terms of `(get-value (t ...))`.
fn value_terms(form: Node<'_>) -> Option<Vec<Node<'_>>> {
    let NodeKind::List(items) = form.kind() else {
        return None;
    };
    let mut items = items.iter();
    let (Some(_), Some(terms), None) = (items.next(), items.next(), items.next()) else {
        return None;
    };
    let NodeKind::List(terms) = terms.kind() else {
        return None;
    };
    let terms: Vec<_> = terms.iter().collect();
    (!terms.is_empty()).then_some(terms)
}

/// The commands the driver reads.
const DRIVEN: &[&str] = &[
    "declare-sort",
    "declare-datatype",
    "declare-datatypes",
    "declare-const",
    "declare-fun",
    "define-fun",
    "assert",
];

/// The commands the ordinary protocol answers for an open route: they do not depend on the logic.
const PROTOCOL: &[&str] = &[
    "set-option",
    "get-option",
    "set-info",
    "get-info",
    "echo",
    "exit",
];

/// Whether [`serve`] may answer `form`: the route is open, or `form` sets a routed logic.
pub fn takes(route: &Option<ScriptRoute>, form: Node<'_>) -> bool {
    route.is_some()
        || matches!(head(form), Some(("set-logic", Some(logic))) if driver(logic).is_some())
}

/// Validates a driven command against the live script without committing it.
#[doc(hidden)]
pub fn validate_command(
    route: &Option<ScriptRoute>,
    form: Node<'_>,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> Result<(), String> {
    let Some(open) = route else {
        return Ok(());
    };
    if matches!(head(form), Some((head, _)) if DRIVEN.contains(&head)) {
        open.driver
            .validate_command(form, &command_control(limits, runtime))?;
    }
    Ok(())
}

/// The control for commands outside checks: `:timeout`
/// limits checks only, so cancellation and the runtime memory signal alone stop them.
fn command_control(
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> CheckControl {
    let limits = CheckLimits {
        timeout: None,
        ..limits.clone()
    };
    CheckControl::with_runtime(&limits, runtime)
}

/// Serves `form` on the route: opens it at a routed `set-logic`, or answers a command of an open
/// route. `None` leaves the form to the ordinary protocol.
pub fn serve(
    route: &mut Option<ScriptRoute>,
    form: Node<'_>,
    start_mode: bool,
    proof_mode: ProofMode,
    limits: &CheckLimits,
) -> Option<Reply> {
    serve_with_runtime(route, form, start_mode, proof_mode, limits, None)
}

/// [`serve`] whose checks also stop on the process runtime's memory signal.
#[doc(hidden)]
pub fn serve_with_runtime(
    route: &mut Option<ScriptRoute>,
    form: Node<'_>,
    start_mode: bool,
    proof_mode: ProofMode,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> Option<Reply> {
    serve_with_core_limits(route, form, start_mode, proof_mode, limits, runtime, None)
}

/// Serves a routed command with the enabled run's remaining named-core budget.
#[doc(hidden)]
pub fn serve_with_core_limits(
    route: &mut Option<ScriptRoute>,
    form: Node<'_>,
    start_mode: bool,
    proof_mode: ProofMode,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
    cores: Option<&CheckLimits>,
) -> Option<Reply> {
    let reply = serve_inner(route, form, start_mode, proof_mode, limits, runtime, cores);
    if changes_assertions(form)
        || (reply == Some(Reply::Success) && matches!(head(form), Some(("push" | "pop", _))))
    {
        if let Some(open) = route {
            if !native_bit_vector_logic(&open.logic) {
                open.last = None;
            }
            open.state.core = None;
            if changes_assertions(form)
                && matches!(reply, Some(Reply::Refused(_) | Reply::Internal(_)))
            {
                open.state.uncertain = true;
            }
        }
    }
    reply
}

/// Prepares the current checked core before the Unsat Core track publishes its status.
#[doc(hidden)]
pub fn prepare_core(
    route: &mut Option<ScriptRoute>,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
) -> CheckStatus {
    let unknown = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
    let Some(open) = route else {
        return unknown;
    };
    let core = open
        .driver
        .core_with_runtime(limits, runtime)
        .unwrap_or_else(|| Err("no checked core path".into()));
    let status = if core.is_ok() {
        CheckStatus::Unsat
    } else {
        unknown
    };
    open.state.core = Some(core);
    open.last = Some(status);
    status
}

fn serve_inner(
    route: &mut Option<ScriptRoute>,
    form: Node<'_>,
    start_mode: bool,
    proof_mode: ProofMode,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
    cores: Option<&CheckLimits>,
) -> Option<Reply> {
    let (head, argument) = head(form)?;
    let Some(open) = route else {
        if head != "set-logic" {
            return None;
        }
        let logic = argument?;
        if (native_bit_vector_logic(logic) || logic == NESTED_ARRAY_LOGIC)
            && (cores.is_some() || proof_mode == ProofMode::Enabled)
        {
            return None;
        }
        let rewrite = (cores.is_none() && matches!(logic, "QF_LIA" | "QF_IDL"))
            .then(|| Rc::new(RewriteSession::new()));
        let driver = core_driver(logic, cores.is_some(), rewrite.clone())?;
        if !start_mode {
            return Some(Reply::Refused("set-logic is a start-mode command".into()));
        }
        if proof_mode == ProofMode::Enabled {
            return Some(Reply::Refused(format!(
                "{logic}: proofs are not produced for this logic"
            )));
        }
        #[cfg(not(feature = "certify"))]
        let difference = driver
            .uses_integer_join()
            .then(crate::check_control::DifferenceSession::default);
        *route = Some(ScriptRoute {
            logic: logic.to_owned(),
            driver,
            last: None,
            state: RouteState {
                rewrite,
                #[cfg(not(feature = "certify"))]
                difference,
                native_prefix: native_bit_vector_logic(logic)
                    || matches!(
                        logic,
                        "QF_UFBVLIA" | "QF_AUFBVLIA" | "QF_AUFBVNIA" | NESTED_ARRAY_LOGIC
                    ),
                cores: cores.is_some(),
                ..RouteState::default()
            },
        });
        return if route.as_ref().is_some_and(|open| open.state.native_prefix) {
            None
        } else {
            Some(Reply::Success)
        };
    };
    if open.state.native_prefix
        && !native_bit_vector_logic(&open.logic)
        && if open.logic == NESTED_ARRAY_LOGIC {
            fp::mentions_nested_form(form)
        } else {
            mixed_syntax(form)
        }
    {
        open.state.native_prefix = false;
    }
    if matches!(
        head,
        "check-sat" | "check-sat-assuming" | "reset" | "reset-assertions" | "set-logic"
    ) {
        open.driver.invalidate_refutation();
        open.state.core = None;
    }
    if head == "reset" {
        if !matches!(form.kind(), NodeKind::List(items) if items.len() == 1) {
            return Some(Reply::Refused("reset takes no arguments".into()));
        }
        *route = None;
        return None;
    }
    if head == "set-logic" {
        return Some(Reply::Refused("set-logic is a start-mode command".into()));
    }
    if head == "get-info" && argument == Some(":reason-unknown") {
        if open.state.native_prefix && open.last != Some(CheckStatus::Unsat) {
            return None;
        }
        return Some(Reply::ReasonUnknown(open.last));
    }
    if head == "reset-assertions"
        && matches!(form.kind(), NodeKind::List(items) if items.len() == 1)
    {
        let mut driver = core_driver(&open.logic, open.state.cores, open.state.rewrite.clone())
            .expect("an open route's logic");
        let control = command_control(limits, runtime);
        for command in &open.state.globals {
            let syntax = Syntax::from_tree(command);
            if let Err(error) = driver.global_command(syntax.root(), &control) {
                return Some(Reply::Refused(format!("{}: {error}", open.logic)));
            }
        }
        open.driver = driver;
        #[cfg(not(feature = "certify"))]
        {
            if open.state.difference.is_some() {
                open.state.difference = Some(Default::default());
            }
        }
        open.state.depth = 0;
        open.state.pending_names.clear();
        return if open.state.native_prefix {
            None
        } else {
            Some(Reply::Success)
        };
    }
    if matches!(head, "push" | "pop") {
        let levels = argument.and_then(|text| text.parse().ok());
        let changed = if head == "push" {
            open.driver.push(levels)
        } else {
            open.driver.pop(levels)
        };
        match changed {
            Some(Ok(())) => {
                let levels = levels.expect("the driver accepted a numeral");
                if head == "push" {
                    open.state.depth += levels;
                } else {
                    open.state.depth -= levels;
                    let control = command_control(limits, runtime);
                    for (depth, command) in std::mem::take(&mut open.state.pending_names) {
                        if depth > open.state.depth {
                            let syntax = Syntax::from_tree(&command);
                            if let Err(error) = open.driver.global_command(syntax.root(), &control)
                            {
                                return Some(Reply::Refused(format!("{}: {error}", open.logic)));
                            }
                        } else {
                            open.state.pending_names.push((depth, command));
                        }
                    }
                }
                return if open.state.native_prefix {
                    None
                } else {
                    Some(Reply::Success)
                };
            }
            Some(Err(_)) if native_bit_vector_logic(&open.logic) => {
                open.state.uncertain = true;
                return None;
            }
            Some(Err(error)) => return Some(Reply::Refused(format!("{}: {error}", open.logic))),
            None => {
                open.state.uncertain = true;
                open.last = None;
            }
        }
    }
    if open.state.native_prefix && !DRIVEN.contains(&head) && head != "define-sort" {
        return None;
    }
    if open.state.uncertain && matches!(head, "check-sat" | "check-sat-assuming") {
        let status = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
        open.last = Some(status);
        return Some(Reply::Status(status));
    }
    if MODEL.contains(&head) && open.driver.serves_models() {
        let control = command_control(limits, runtime);
        if open.last != Some(CheckStatus::Sat) || !open.driver.has_model() {
            return Some(Reply::Refused("no current sat model".into()));
        }
        return Some(if head == "get-model" {
            match open.driver.model(&control) {
                Ok(text) => Reply::Model(text),
                Err(error) => Reply::Internal(error),
            }
        } else {
            match value_terms(form) {
                Some(terms) => match open.driver.values(&terms, &control) {
                    Ok(values) => Reply::Values(values),
                    Err(error) => Reply::Refused(format!("{}: {error}", open.logic)),
                },
                None => Reply::Refused("get-value takes a non-empty list of terms".into()),
            }
        });
    }
    if head == "get-unsat-core" {
        if open.state.uncertain {
            return Some(Reply::Refused("no current unsat check".into()));
        }
        if cores.is_some()
            && !matches!(open.logic.as_str(), "QF_DT" | "QF_UFDT")
            && !matches!(form.kind(), NodeKind::List(items) if items.len() == 1)
        {
            return Some(Reply::Refused("get-unsat-core takes no arguments".into()));
        }
        if let Some(core) = &open.state.core {
            return Some(match core {
                Ok(names) => Reply::Core(names.clone()),
                Err(reason) => Reply::Refused(reason.clone()),
            });
        }
        if let Some(answer) =
            cores.and_then(|limits| open.driver.core_with_runtime(limits, runtime.clone()))
        {
            return Some(match answer {
                Ok(names) => Reply::Core(names),
                Err(reason) => Reply::Refused(reason),
            });
        }
    }
    if head == "check-sat-assuming" {
        let control = Rc::new(CheckControl::with_runtime(limits, runtime.clone()));
        #[cfg(not(feature = "certify"))]
        let control = open.state.difference_control(control);
        if let Some(answer) = open.driver.check_assuming(form, control.clone()) {
            let status = match answer {
                Ok(Decision::Unsat) => CheckStatus::Unsat,
                Ok(Decision::Sat) => CheckStatus::Sat,
                _ => CheckStatus::Unknown(unknown_reason(&control)),
            };
            #[cfg(not(feature = "certify"))]
            open.state.finish_difference(&control);
            open.last = Some(status);
            return Some(Reply::Status(status));
        }
    }
    if REFUSED.contains(&head) {
        return Some(Reply::Refused(format!(
            "{head} is not available for {}: this logic answers status only",
            open.logic
        )));
    }
    if DRIVEN.contains(&head)
        || (head == "define-sort"
            && (cfg!(feature = "certify") && equality::Driver::new(&open.logic).is_some()
                || matches!(
                    open.logic.as_str(),
                    "QF_UFBV"
                        | "QF_AUFBV"
                        | "QF_UFLRA"
                        | "QF_UFLIA"
                        | "QF_UFIDL"
                        | "QF_AUFLIA"
                        | "QF_ALIA"
                        | "ALIA"
                        | "ANIA"
                        | "UFNIA"
                        | "AUFNIRA"
                        | "UFDTNIA"
                        | "UFNRA"
                        | "QF_FP"
                        | "QF_BVFP"
                        | "QF_ABVFP"
                        | NESTED_ARRAY_LOGIC
                        | "QF_FPLRA"
                        | "QF_BVFPLRA"
                        | "ABVFP"
                        | "BVFP"
                        | "BVFPLRA"
                        | "FPLRA"
                        | "QF_ABVFPLRA"
                        | "QF_UFFPDTNIRA"
                        | "QF_UFFP"
                        | "QF_AUFBVFP"
                        | "FP"
                        | "QF_UFNIA"
                        | "QF_UFNRA"
                        | "QF_ANIA"
                        | "QF_AUFNIA"
                        | "QF_UFBVLIA"
                        | "QF_AUFBVLIA"
                        | "QF_AUFBVNIA"
                        | "QF_BVLRA"
                        | "QF_UFDTLIA"
                        | "QF_UFDTLIRA"
                        | "QF_LIRA"
                        | "QF_NIRA"
                        | "QF_UFDTNIA"
                        | "QF_UFBVDT"
                )))
    {
        let global = open.state.global_declarations && head != "assert";
        let control = command_control(limits, runtime);
        let answer = if global {
            open.driver.global_command(form, &control)
        } else {
            open.driver.command(form, &control)
        };
        return Some(match answer {
            Ok(()) => {
                if global {
                    open.state.globals.push(form.to_sexpr());
                } else if open.state.global_declarations && head == "assert" {
                    if let Some(command) = named_definitions(form) {
                        open.state.globals.push(command.clone());
                        open.state.pending_names.push((open.state.depth, command));
                    }
                }
                if open.state.native_prefix {
                    return None;
                }
                Reply::Success
            }
            Err(error) => Reply::Refused(format!("{}: {error}", open.logic)),
        });
    }
    if PROTOCOL.contains(&head) {
        return None;
    }
    if head != "check-sat" {
        return Some(Reply::Refused(format!(
            "{head} is not supported for {}",
            open.logic
        )));
    }
    let control = Rc::new(CheckControl::with_runtime(limits, runtime));
    #[cfg(not(feature = "certify"))]
    let control = open.state.difference_control(control);
    let status = match open.driver.check(control.clone()) {
        Ok(Decision::Sat) => CheckStatus::Sat,
        Ok(Decision::Unsat) => CheckStatus::Unsat,
        Ok(Decision::Unknown) => CheckStatus::Unknown(unknown_reason(&control)),
        // A stop during the check leaves it undecided; any other failure is internal.
        Err(_) if control.poll().is_err() => CheckStatus::Unknown(unknown_reason(&control)),
        Err(error) => {
            open.last = None;
            return Some(Reply::Internal(error));
        }
    };
    #[cfg(not(feature = "certify"))]
    open.state.finish_difference(&control);
    open.last = Some(status);
    Some(Reply::Status(status))
}

fn unknown_reason(control: &CheckControl) -> UnknownReason {
    match control.poll() {
        Err(reason) => UnknownReason::Stopped(reason),
        Ok(()) => UnknownReason::IncompleteReasoning,
    }
}

/// The command name of `form` and its first argument when that is an atom.
fn head(form: Node<'_>) -> Option<(&str, Option<&str>)> {
    let NodeKind::List(items) = form.kind() else {
        return None;
    };
    let mut items = items.iter();
    let name = match items.next()?.kind() {
        // Command names are SMT-LIB reserved words.
        NodeKind::Atom(token)
            if matches!(token.kind(), TokenKind::Reserved | TokenKind::SimpleSymbol) =>
        {
            token.text()
        }
        _ => return None,
    };
    let argument = items.next().and_then(|item| match item.kind() {
        NodeKind::Atom(token)
            if name != "set-logic"
                || matches!(
                    token.kind(),
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) =>
        {
            Some(token.text())
        }
        _ => None,
    });
    Some((name, argument))
}

#[cfg(test)]
mod tests;

fn mixed_syntax(form: Node<'_>) -> bool {
    let NodeKind::List(items) = form.kind() else {
        return false;
    };
    let mut fields = items.iter();
    let Some(command) = fields.next() else {
        return false;
    };
    let NodeKind::Atom(command) = command.kind() else {
        return false;
    };
    if command.kind() != TokenKind::Reserved {
        return false;
    }
    match command.text() {
        "assert" => fields.next().is_some_and(mixed_term),
        "declare-const" => {
            fields.next();
            fields.next().is_some_and(|sort| mixed_sort(sort, &[]))
        }
        "declare-fun" => {
            fields.next();
            fields.any(|sort| mixed_sort(sort, &[]))
        }
        "define-fun" => {
            fields.next();
            if let Some(parameters) = fields.next() {
                if let NodeKind::List(parameters) = parameters.kind() {
                    for parameter in parameters.iter() {
                        if let NodeKind::List(pair) = parameter.kind() {
                            if pair.iter().nth(1).is_some_and(|sort| mixed_sort(sort, &[])) {
                                return true;
                            }
                        }
                    }
                }
            }
            if fields.next().is_some_and(|sort| mixed_sort(sort, &[])) {
                return true;
            }
            fields.next().is_some_and(mixed_term)
        }
        "define-sort" => {
            fields.next();
            let parameters: Vec<&str> = fields
                .next()
                .map(|parameters| match parameters.kind() {
                    NodeKind::List(parameters) => parameters
                        .iter()
                        .filter_map(|p| match p.kind() {
                            NodeKind::Atom(p)
                                if matches!(
                                    p.kind(),
                                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                                ) =>
                            {
                                Some(p.text())
                            }
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                })
                .unwrap_or_default();
            fields
                .next()
                .is_some_and(|sort| mixed_sort(sort, &parameters))
        }
        _ => false,
    }
}

fn mixed_sort(sort: Node<'_>, parameters: &[&str]) -> bool {
    let mut pending = vec![sort];
    while let Some(sort) = pending.pop() {
        match sort.kind() {
            NodeKind::Atom(token)
                if matches!(
                    token.kind(),
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) && matches!(token.text(), "Int" | "Real")
                    && !parameters.contains(&token.text()) =>
            {
                return true
            }
            NodeKind::List(items) => pending.extend(items.iter()),
            _ => {}
        }
    }
    false
}

fn mixed_term(term: Node<'_>) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term.kind() {
            NodeKind::Atom(token)
                if matches!(token.kind(), TokenKind::Numeral | TokenKind::Decimal) =>
            {
                return true
            }
            NodeKind::List(items) => {
                let mut arguments = items.iter();
                let Some(head) = arguments.next() else {
                    continue;
                };
                match head.kind() {
                    NodeKind::Atom(token) => match (token.kind(), token.text()) {
                        (TokenKind::SimpleSymbol | TokenKind::QuotedSymbol, "bv2nat" | "ubv_to_int") => return true,
                        (TokenKind::Reserved, "!") => { if let Some(body) = arguments.next() { pending.push(body); } }
                        (TokenKind::Reserved, "let") => {
                            if let Some(bindings) = arguments.next() {
                                if let NodeKind::List(bindings) = bindings.kind() {
                                    for binding in bindings.iter() {
                                        if let NodeKind::List(pair) = binding.kind() {
                                            if let Some(value) = pair.iter().nth(1) { pending.push(value); }
                                        }
                                    }
                                }
                            }
                            if let Some(body) = arguments.next() { pending.push(body); }
                        }
                        (TokenKind::Reserved, "_") => {
                            if arguments.next().is_some_and(|name| matches!(name.kind(), NodeKind::Atom(token) if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) && matches!(token.text(), "int2bv" | "nat2bv"))) { return true; }
                        }
                        _ => pending.extend(arguments),
                    },
                    NodeKind::List(operator) => {
                        let mut operator = operator.iter();
                        if operator.next().is_some_and(|n| matches!(n.kind(), NodeKind::Atom(t) if t.kind() == TokenKind::Reserved && t.text() == "_"))
                            && operator.next().is_some_and(|n| matches!(n.kind(), NodeKind::Atom(t) if matches!(t.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) && matches!(t.text(), "int2bv" | "nat2bv"))) { return true; }
                        pending.extend(arguments);
                    }
                }
            }
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod lia_rewrite_tests;

#[cfg(test)]
mod lia_rewrite_cost_tests;
