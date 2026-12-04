//! Isolated self-check of a returned unsat core.
//!
//! Gates every reduced core the shrink pass returns. The pass minimizes on a retained selector
//! encoder and its probes are assumptions on that one base; the self-check refuses to read the
//! final verdict off that base. It re-solves the final core as a standalone problem through the
//! same checked route an ordinary check-sat takes, on a fresh session, so a printed core is
//! always one a fresh check-sat refutes.
//!
//! At most two isolated solves, never on the pass's encoder. First the problem of exactly the
//! assertions the core names plus the file's declarations and unnamed background; only if that
//! fails to refute, the full live-name list. The caller's control governs both solves; the
//! self-check takes no budget of its own, because it is a verification solve and inherits the
//! same wall-clock and resource limits that bound the pass and the final answer.
//!
//! The outcome is typed so no path can hand back names the re-solve did not refute: `Verified`
//! clears the core, `FullListVerified` clears only the full list, `Unavailable` returns no names
//! at all (the unsat answer stands and the core is reported unavailable).

use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::session::Session;

/// Why the isolated re-solve failed to refute a name list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelfCheckReason {
    /// The full live-name list solved Sat.
    Sat,
    /// The full live-name list was not decided.
    Unknown,
    /// The full live-name list was stopped by the caller's control.
    Stopped,
}

/// The self-check's verdict; the caller maps it to the names it may return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelfCheckOutcome {
    /// The core re-solved unsat through the checked route; the core may be returned.
    Verified,
    /// The core did not refute, but the full live-name list did; the full list is returned.
    FullListVerified,
    /// Neither the core nor the full list refuted; no names are returned.
    Unavailable(SelfCheckReason),
}

/// The terminal result of one isolated solve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IsolatedAnswer {
    Unsat,
    Sat,
    Unknown,
    Stopped,
}

/// One complete top-level form, in source order, from a source string.
fn forms(source: &str) -> Vec<SExpr> {
    controlled_forms(source, None).expect("uncontrolled parsing cannot stop")
}

fn controlled_forms(
    source: &str,
    control: Option<&CheckControl>,
) -> Result<Vec<SExpr>, StopReason> {
    if let Some(control) = control {
        control.poll()?;
    }
    let mut reader = SExprReader::new("selfcheck.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut out = Vec::new();
    loop {
        if let Some(control) = control {
            control.poll()?;
        }
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => out.push(form),
            _ => break,
        }
    }
    Ok(out)
}

/// The atom at the head of a form, or the empty string if the form has none.
fn head(form: &SExpr) -> &str {
    match &form.kind {
        SExprKind::List(children) => match &children[0].kind {
            SExprKind::Atom(token) => &token.text,
            _ => "",
        },
        _ => "",
    }
}

/// The original source reduced to exactly the assertions the core names: the declarations and
/// the unnamed background are kept, and every named assertion not in `keep` is dropped. The n-th
/// assert form is the snapshot's n-th assertion.
pub(super) fn reduce(source: &str, snapshot: &QuerySnapshot, keep: &[AssertionId]) -> String {
    controlled_reduce(source, snapshot, keep, None).expect("uncontrolled reduction cannot stop")
}

fn controlled_reduce(
    source: &str,
    snapshot: &QuerySnapshot,
    keep: &[AssertionId],
    control: Option<&CheckControl>,
) -> Result<String, StopReason> {
    let keep: FxHashSet<AssertionId> = keep.iter().copied().collect();
    let mut out = String::new();
    let mut ordinal = 0usize;
    for form in controlled_forms(source, control)? {
        if let Some(control) = control {
            control.poll()?;
        }
        match head(&form) {
            "get-unsat-core" | "set-option" => continue,
            "assert" => {
                let assertion = &snapshot.assertions()[ordinal];
                ordinal += 1;
                if assertion.original_name.is_some() && !keep.contains(&assertion.id) {
                    continue;
                }
            }
            _ => {}
        }
        out.push_str(&source[form.span.start..form.span.end]);
        out.push('\n');
    }
    Ok(out)
}

/// The original source reduced to the full live-name list: every assertion kept, only the
/// core-requesting and option forms dropped.
fn full_list(source: &str) -> String {
    let mut out = String::new();
    for form in forms(source) {
        match head(&form) {
            "get-unsat-core" | "set-option" => continue,
            _ => {}
        }
        out.push_str(&source[form.span.start..form.span.end]);
        out.push('\n');
    }
    out
}

/// Replays one source form with the CLI's array, quantified and bit-vector logic selection.
pub(crate) fn replay_form(session: &mut Session, form: SExpr) -> Option<()> {
    match execute(session, form, CheckLimits::default()).ok()?.kind {
        CommandOutcomeKind::Request(CommandRequest::SetLogic(Logic::QfAx)) => {
            let config = SessionConfig {
                logic: Logic::QfAx,
                ..SessionConfig::default()
            };
            session.reset_with_config(config).ok()
        }
        CommandOutcomeKind::Request(CommandRequest::SetLogic(logic))
            if logic.is_bit_vector() || logic == Logic::Uf =>
        {
            session.set_logic(logic).ok()
        }
        _ => Some(()),
    }
}

/// A fresh session of `source`, solved through the ordinary checked route under `control`.
///
/// The session is built from `source` alone (the check-sat and option forms are skipped and the
/// snapshot is captured directly), so the solve shares nothing with the pass's encoder or
/// selector base. The caller's `control` is the only thing it shares: its stop and its resource
/// limits bound this solve exactly as they bound the pass.
fn isolated(source: &str, control: &CheckControl, stats: &mut EngineStats) -> IsolatedAnswer {
    let mut session = Session::new();
    let Ok(forms) = controlled_forms(source, Some(control)) else {
        return IsolatedAnswer::Stopped;
    };
    for form in forms {
        if control.poll().is_err() {
            return IsolatedAnswer::Stopped;
        }
        match head(&form) {
            "get-unsat-core" | "set-option" | "check-sat" => continue,
            _ => {}
        }
        if replay_form(&mut session, form).is_none() {
            return IsolatedAnswer::Unknown;
        }
    }
    let (limits, capture) = control.capture_control();
    let prepared = match session.prepare_controlled_query_inputs_with_control(&[], limits, capture)
    {
        Ok(prepared) => prepared,
        Err(_) => return IsolatedAnswer::Unknown,
    };
    let snapshot = match prepared.snapshot() {
        Some(snapshot) => snapshot.clone(),
        None if prepared.stop_reason().is_some() => return IsolatedAnswer::Stopped,
        None => return IsolatedAnswer::Unknown,
    };
    #[cfg(feature = "certify")]
    if snapshot.is_quantified() && !snapshot.config().logic.is_bit_vector() {
        return session.isolated_quantified_answer(&snapshot, control);
    }
    if snapshot.config().logic == Logic::QfAx {
        return session.isolated_array_answer(snapshot, control);
    }
    if snapshot.config().logic.is_bit_vector() {
        return session.isolated_bit_vector_answer(snapshot, control);
    }
    let (answer, evidence) = solve_checked(&snapshot, control, stats);
    isolated_answer(answer, evidence)
}

/// The original source reduced to the named assertions `keep` (with the declarations and the
/// unnamed background), solved as an isolated problem through the checked route under `control`.
pub(crate) fn resolve_subset(
    source: &str,
    snapshot: &QuerySnapshot,
    keep: &[AssertionId],
    control: &CheckControl,
    stats: &mut EngineStats,
) -> IsolatedAnswer {
    match controlled_reduce(source, snapshot, keep, Some(control)) {
        Ok(reduced) => isolated(&reduced, control, stats),
        Err(_) => IsolatedAnswer::Stopped,
    }
}

pub(super) fn isolated_answer<F>(
    answer: EngineAnswer<F>,
    evidence: Option<crate::certify::UnsatEvidenceLevel>,
) -> IsolatedAnswer {
    match answer {
        EngineAnswer::Unsat(_) if evidence.is_some() => IsolatedAnswer::Unsat,
        EngineAnswer::Unsat(_) => IsolatedAnswer::Unknown,
        EngineAnswer::Sat(_) => IsolatedAnswer::Sat,
        EngineAnswer::Stopped(_) => IsolatedAnswer::Stopped,
        _ => IsolatedAnswer::Unknown,
    }
}

/// Re-solve the final `core` (and, if that fails, the full live-name list) as an isolated
/// problem through the checked route. The `control` is the caller's; the self-check adds no
/// budget of its own. `core` is the pass's final core in any order; the assertion ids must be
/// from `snapshot` (the original problem).
pub(crate) fn self_check(
    source: &str,
    snapshot: &QuerySnapshot,
    core: &[AssertionId],
    control: &CheckControl,
    stats: &mut EngineStats,
) -> SelfCheckOutcome {
    let core_problem = reduce(source, snapshot, core);
    match isolated(&core_problem, control, stats) {
        // The core refuted as an isolated problem through the checked route: it may be returned.
        IsolatedAnswer::Unsat => SelfCheckOutcome::Verified,
        // The core did not refute — sat, not decided, or the re-solve stopped (a spent budget or
        // the caller's stop). The full live-name list is the only name set that still stands; if
        // it too does not refute, the core is unavailable. A stopped core re-solve reaches the
        // full list under the same exhausted control, so the extra solve is a no-op.
        IsolatedAnswer::Sat | IsolatedAnswer::Unknown | IsolatedAnswer::Stopped => {
            let full_problem = full_list(source);
            match isolated(&full_problem, control, stats) {
                IsolatedAnswer::Unsat => SelfCheckOutcome::FullListVerified,
                IsolatedAnswer::Sat => SelfCheckOutcome::Unavailable(SelfCheckReason::Sat),
                IsolatedAnswer::Unknown => SelfCheckOutcome::Unavailable(SelfCheckReason::Unknown),
                IsolatedAnswer::Stopped => SelfCheckOutcome::Unavailable(SelfCheckReason::Stopped),
            }
        }
    }
}
