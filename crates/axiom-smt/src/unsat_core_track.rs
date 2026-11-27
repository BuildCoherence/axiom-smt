//! Named unsat cores on the command line: `:produce-unsat-cores` and `get-unsat-core`, served
//! before ordinary command execution in plain SMT-LIB and on the Unsat Core track.

use std::cell::{Cell, RefCell};
use std::io::{self, Write};
use std::time::{Duration, Instant};

use axiom_smt::command::AppliedCommand;
use axiom_smt::query::{CheckLimits, Logic, QuerySnapshot};
use axiom_smt::reader::{Node, NodeKind, ReadOutcome, SExprKind, SExprReader, TokenKind};
use axiom_smt::session::{
    core_command, CheckStatus, CoreCommand, PreparedCheck, Session, UnknownReason,
};

use crate::competition_profile::{classify, CompetitionTrack};
use crate::{competition_request, render_expr, response, success, ProtocolState};

/// The fraction of remaining time reserved for publishing the checked core.
const ANSWER_MARGIN_SHARE: u32 = 20;
const PREPARATION_GROWTH: u32 = 2;

/// The live declarations, definitions and assertions as source forms, in assertion-stack order:
/// the script the core's isolated re-solve reads.
#[derive(Default)]
struct LiveScript {
    forms: Vec<String>,
    /// The form count at each open `push` level, innermost last.
    levels: Vec<usize>,
    /// The forms that `reset-assertions` keeps: the logic.
    base: usize,
    /// Changes with every assertion-stack command, so a core request sees a stale check.
    version: u64,
}

/// The run's core state: the live script while `:produce-unsat-cores` is on, and the query of
/// the last check with the script version it saw.
pub(crate) struct CoreRequest {
    started: Instant,
    limit: Duration,
    track: bool,
    script: LiveScript,
    query: Option<(QuerySnapshot, u64)>,
    answer: Option<String>,
}

thread_local! {
    // The solver thread's request, kept outside `ProtocolState` so builds without cores compile
    // the protocol code unchanged.
    static REQUEST: RefCell<Option<CoreRequest>> = const { RefCell::new(None) };
    // `:produce-unsat-cores` as last set in start mode: a run without it keeps no script and no
    // query, and pays one flag read per accepted form or check.
    static ENABLED: Cell<bool> = const { Cell::new(false) };
}

/// Starts the run's core state: on the Unsat Core track and on a run without a track; capture
/// runs and the other tracks serve no core.
pub(crate) fn begin(
    track: Option<CompetitionTrack>,
    capture_cli: bool,
    started: Instant,
    limit: Duration,
) {
    ENABLED.set(false);
    REQUEST.with_borrow_mut(|request| {
        *request = (!capture_cli && matches!(track, None | Some(CompetitionTrack::UnsatCore)))
            .then(|| CoreRequest {
                started,
                limit,
                track: track.is_some(),
                script: LiveScript::default(),
                query: None,
                answer: None,
            });
    });
}

/// The numeral argument of a `push` or `pop` form that the session accepted.
fn levels(form: Node<'_>) -> usize {
    match form.kind() {
        NodeKind::List(items) => items.iter().nth(1).map_or(0, |count| match count.kind() {
            NodeKind::Atom(token) => token.text().parse().unwrap_or(0),
            NodeKind::List(_) => 0,
        }),
        NodeKind::Atom(_) => 0,
    }
}

/// Follows an accepted form in the live script while `:produce-unsat-cores` is on; `applied` is
/// `None` for an accepted `set-logic`.
pub(crate) fn record(form: Node<'_>, applied: Option<AppliedCommand>) {
    if !ENABLED.get() {
        return;
    }
    REQUEST.with_borrow_mut(|request| {
        let Some(request) = request else {
            return;
        };
        let script = &mut request.script;
        request.answer = None;
        script.version += 1;
        match applied {
            Some(AppliedCommand::Reset) => {
                *script = LiveScript::default();
                ENABLED.set(false);
            }
            Some(AppliedCommand::ResetAssertions) => {
                script.forms.truncate(script.base);
                script.levels.clear();
            }
            Some(AppliedCommand::Push) => {
                let open = script.forms.len();
                script
                    .levels
                    .extend(std::iter::repeat_n(open, levels(form)));
            }
            Some(AppliedCommand::Pop) => {
                let kept = script.levels.len().saturating_sub(levels(form));
                if let Some(&open) = script.levels.get(kept) {
                    script.forms.truncate(open);
                }
                script.levels.truncate(kept);
            }
            None => {
                script.forms.push(render_expr(&form.to_sexpr()));
                script.base = script.forms.len();
            }
            Some(_) => script.forms.push(render_expr(&form.to_sexpr())),
        }
    });
}

/// Keeps the query of the check that just started, with the script version it saw.
pub(crate) fn capture(prepared: &PreparedCheck) {
    if !ENABLED.get() {
        return;
    }
    REQUEST.with_borrow_mut(|request| {
        if let Some(request) = request {
            request.answer = None;
            request.query = prepared
                .snapshot()
                .map(|query| (query.clone(), request.script.version));
        }
    });
}

pub(crate) fn route_cores(state: &ProtocolState) -> Option<CheckLimits> {
    if !ENABLED.get() {
        return None;
    }
    REQUEST.with_borrow(|request| request.as_ref().map(|request| core_limits(request, state)))
}

fn core_limits(request: &CoreRequest, state: &ProtocolState) -> CheckLimits {
    #[allow(clippy::disallowed_methods, reason = "R B443")]
    if request.track {
        CheckLimits {
            timeout: Some(core_budget(request.limit, request.started.elapsed())),
            cancellation: None,
        }
    } else {
        state.check_limits()
    }
}

pub(crate) fn guarded() -> bool {
    REQUEST.with_borrow(|request| request.as_ref().is_some_and(|request| request.track))
}

#[allow(clippy::disallowed_methods, reason = "R B446")]
fn prepare_with_budget<T, E>(
    limits: CheckLimits,
    anchor: Duration,
    mut attempt: impl FnMut(CheckLimits) -> Result<T, E>,
) -> Result<T, E> {
    let Some(total) = limits.timeout else {
        return attempt(limits);
    };
    #[allow(clippy::disallowed_methods, reason = "R B444")]
    let started = Instant::now();
    let mut slice =
        axiom_smt::script_route::core_probe_budget(anchor).saturating_mul(PREPARATION_GROWTH);
    let mut remaining = total;
    loop {
        let budget = slice.min(remaining);
        let result = attempt(CheckLimits {
            timeout: Some(budget),
            ..limits.clone()
        });
        if result.is_ok() || budget == remaining {
            return result;
        }
        slice = slice.saturating_mul(PREPARATION_GROWTH);
        remaining = total.saturating_sub(started.elapsed());
    }
}

fn prepare_native_with_budget<T, E>(
    logic: Logic,
    limits: CheckLimits,
    anchor: Duration,
    mut attempt: impl FnMut(CheckLimits) -> Result<T, E>,
) -> Result<T, E> {
    if matches!(logic, Logic::QfUf | Logic::QfAx) {
        // Selector deletion can return a checked partial core when its budget ends.
        // A successful short attempt therefore does not mean minimization has finished.
        attempt(limits)
    } else {
        prepare_with_budget(limits, anchor, attempt)
    }
}

pub(crate) fn prepare_route(
    state: &mut ProtocolState,
    runtime: Option<axiom_smt::__runtime::RuntimeResources>,
) -> CheckStatus {
    let Some(limits) = route_cores(state) else {
        return CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
    };
    crate::script_route::prepare_core(&mut state.route, &limits, runtime)
}

pub(crate) fn prepare(
    session: &Session,
    state: &ProtocolState,
    status: CheckStatus,
) -> CheckStatus {
    if status != CheckStatus::Unsat || !guarded() {
        return status;
    }
    let ready = REQUEST.with_borrow_mut(|request| {
        request
            .as_mut()
            .is_some_and(|request| matches!(answer(session, request, state), Ok(Ok(_))))
    });
    if ready {
        status
    } else {
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    }
}

/// The remaining track time after reserving the answer margin.
fn core_budget(limit: Duration, elapsed: Duration) -> Duration {
    // The Unsat Core profile rejects a second check, so preparation needs no later check's share.
    let remaining = limit.saturating_sub(elapsed);
    remaining.saturating_sub(remaining / ANSWER_MARGIN_SHARE)
}

/// Writes `name` bare when it reads back as that simple symbol, and quoted otherwise.
fn core_symbol(name: &str) -> String {
    let mut reader = SExprReader::new("core-name");
    let simple = reader.feed(name.as_bytes()).is_ok() && {
        reader.finish();
        matches!(reader.next_form(), Ok(ReadOutcome::Item(form))
            if matches!(&form.kind, SExprKind::Atom(token)
                if token.kind == TokenKind::SimpleSymbol && token.text == name))
    };
    if simple {
        name.to_owned()
    } else {
        format!("|{name}|")
    }
}

/// The core line for the current check, or the error message that replaces it.
fn answer(
    session: &Session,
    request: &mut CoreRequest,
    state: &ProtocolState,
) -> io::Result<Result<String, String>> {
    if !session.produce_unsat_cores() {
        return Ok(Err(String::from(":produce-unsat-cores is false")));
    }
    let Some((query, version)) = &request.query else {
        return Ok(Err(String::from("no current unsat check")));
    };
    if *version != request.script.version {
        return Ok(Err(String::from(
            "the assertion stack changed since the check",
        )));
    }
    if request.track {
        if let Some(line) = &request.answer {
            return Ok(Ok(line.clone()));
        }
    }
    let limits = core_limits(request, state);
    let source = request.script.forms.join("\n");
    let core = competition_request(state.stop_on_error, || {
        #[cfg(feature = "test-panic-injection")]
        crate::panic_injection::inject("core");
        let check = |limits| session.checked_named_core(query, &source, limits);
        if request.track {
            #[allow(
                clippy::disallowed_methods,
                reason = "Measure the completed check's effort."
            )]
            let anchor = request.started.elapsed();
            prepare_native_with_budget(query.config().logic, limits, anchor, check)
        } else {
            check(limits)
        }
    })?;
    let line = core
        .map(|names| {
            let names: Vec<_> = names.iter().map(|name| core_symbol(name)).collect();
            format!("({})", names.join(" "))
        })
        .map_err(|refusal| format!("unsat core unavailable: {refusal:?}"));
    if request.track {
        if let Ok(line) = &line {
            request.answer = Some(line.clone());
        }
    }
    Ok(line)
}

/// Whether `form` may be a named-core command: a list headed by `get-unsat-core`, or by
/// `set-option` or `get-option` with `:produce-unsat-cores`. Every other form reaches ordinary
/// execution without the full parse, whose refusal builds an error.
fn may_be_core_command(form: Node<'_>) -> bool {
    let NodeKind::List(items) = form.kind() else {
        return false;
    };
    let mut items = items.iter();
    let Some(NodeKind::Atom(head)) = items.next().map(Node::kind) else {
        return false;
    };
    match head.text() {
        "get-unsat-core" => true,
        "set-option" | "get-option" => matches!(items.next().map(Node::kind),
            Some(NodeKind::Atom(key)) if key.text() == ":produce-unsat-cores"),
        _ => false,
    }
}

/// Serves a named-core command in place of ordinary execution, writing its response or its
/// protocol error, and returns whether it did. A served command commits its profile transition,
/// staged again from the unchanged profile, as the read loop stages it. Kept out of line so that
/// the read loop's frame, which a deeply nested form's rejection runs beneath, holds none of
/// these temporaries.
#[inline(never)]
pub(crate) fn serve_form(
    form: Node<'_>,
    session: &mut Session,
    state: &mut ProtocolState,
    output: &mut impl Write,
    had_error: &mut bool,
) -> io::Result<bool> {
    match serve(form, session, state, output)? {
        None => return Ok(false),
        Some(Ok(())) => {
            if let Some(profile) = &mut state.profile {
                profile
                    .preflight(classify(form))
                    .and_then(|pending| profile.commit(pending))
                    .map_err(|_| io::Error::other("profile commit failed"))?;
            }
        }
        Some(Err(message)) => {
            crate::protocol_error(output, &message)?;
            *had_error = true;
        }
    }
    Ok(true)
}

/// Serves a named-core command, writing its response; `Some(Err)` carries the protocol error
/// to write instead, and `None` leaves the form to ordinary execution.
pub(crate) fn serve(
    form: Node<'_>,
    session: &mut Session,
    state: &ProtocolState,
    output: &mut impl Write,
) -> io::Result<Option<Result<(), String>>> {
    if !may_be_core_command(form) {
        return Ok(None);
    }
    REQUEST.with_borrow_mut(|request| {
        let Some(request) = request else {
            return Ok(None);
        };
        Ok(match core_command(form) {
            Some(CoreCommand::SetProduceUnsatCores(_)) if !state.start_mode => Some(Err(
                String::from(":produce-unsat-cores is a start-mode option"),
            )),
            Some(CoreCommand::SetProduceUnsatCores(enabled)) => {
                match session.set_produce_unsat_cores(enabled) {
                    Ok(()) => {
                        request.script = LiveScript::default();
                        request.query = None;
                        request.answer = None;
                        ENABLED.set(enabled);
                        Some(success(output, state).map(Ok)?)
                    }
                    Err(error) => Some(Err(format!(":produce-unsat-cores: {error:?}"))),
                }
            }
            Some(CoreCommand::GetProduceUnsatCores) => {
                Some(response(output, &session.produce_unsat_cores().to_string()).map(Ok)?)
            }
            Some(CoreCommand::GetUnsatCore) => {
                if request.track {
                    return Ok(Some(match &request.answer {
                        Some(line) => response(output, line).map(Ok)?,
                        None => Err(String::from("no current unsat check")),
                    }));
                }
                Some(match answer(session, request, state)? {
                    Ok(line) => response(output, &line).map(Ok)?,
                    Err(message) => Err(message),
                })
            }
            None => None,
        })
    })
}

/// Serves the named-core commands before ordinary execution: a served form ends its loop pass
/// after the profile commits it, and an error is a protocol error that stops a competition run.
/// The statement after `;` runs on every other form.
macro_rules! serve_before {
    ($form:ident, $session:ident, $state:ident, $output:ident, $had_error:ident; $($statement:tt)*) => {
        if $crate::unsat_core_track::serve_form($form, $session, $state, $output, $had_error)? {
            continue;
        }
        $($statement)*
    };
}
pub(crate) use serve_before;

/// Admits `--competition=unsat-core`; the statement after `;` selects every other track value.
macro_rules! admit {
    ($value:ident, $track:ident; $($statement:tt)*) => {
        if $value == "unsat-core" {
            $track = Some(CompetitionTrack::UnsatCore);
        } else {
            $($statement)*
        }
    };
}
pub(crate) use admit;

/// Captures the query of a check before the statement after `;`.
macro_rules! capture_before {
    ($prepared:ident, $form:ident; $($statement:tt)*) => {
        $crate::unsat_core_track::capture(&$prepared);
        $($statement)*
    };
}
pub(crate) use capture_before;

/// Records an accepted form in the live script before the statement after `;`.
macro_rules! record_before {
    ($form:ident, $applied:expr; $($statement:tt)*) => {
        $crate::unsat_core_track::record($form, $applied);
        $($statement)*
    };
}
pub(crate) use record_before;

#[cfg(test)]
#[path = "unsat_core_track_tests.rs"]
mod tests;
