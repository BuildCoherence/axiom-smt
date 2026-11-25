#![cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]

use std::env;
use std::ffi::OsString;
use std::fs::File;
#[cfg(feature = "proofs")]
use std::fs::OpenOptions;
use std::io::{self, Read, Write};
use std::mem::ManuallyDrop;
use std::num::{NonZeroU32, NonZeroU64};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use axiom_smt::check_control::{ResourceKind, StopReason};
use axiom_smt::command::{
    execute_node, execute_uf_node, AppliedCommand, CommandError, CommandErrorKind,
    CommandOutcomeKind, CommandRequest, InfoFlag, OptionName, OptionSetting, SourceRecords,
};
use axiom_smt::engine::search_trace;
use axiom_smt::query::{CheckLimits, Logic, ProofMode, SessionConfig};
use axiom_smt::reader::{
    FormReader, Node, NodeKind, ReadError, ReadOutcome, SExpr, SExprKind, TokenKind,
};
use axiom_smt::script_route::{self, Reply, ScriptRoute};
use axiom_smt::session::{
    CheckError, CheckPhase, CheckStatus, ModelAccessError, PreparedCheck, Session, SessionError,
    UnknownReason,
};

#[cfg(feature = "test-panic-injection")]
mod panic_injection;

mod competition_profile;
use competition_profile::{
    classify, CommandClass, CompetitionTrack, PendingTransition, TrackCommandProfile,
};

mod competition_output;
use competition_output::CompetitionOutput;

mod capture;
use capture::Capture;

mod bit_vector_cli;

const READ_BUFFER_BYTES: usize = 8192;
const SOLVER_STACK_BYTES: usize = 256 * 1024 * 1024;
// The assumed track allowance is overridable at process startup.
#[allow(clippy::disallowed_methods, reason = "L B274")]
const DEFAULT_COMPETITION_TIME_LIMIT: Duration = Duration::from_secs(1200);
const INCREMENTAL_REMAINING_DIVISOR: u32 = 100;
// These logics share remaining competition time between checks.
const INCREMENTAL_BUDGET_LOGICS: &[&str] = &[
    "LIA",
    "QF_LIA",
    "QF_NIA",
    "QF_ALIA",
    "QF_AUFLIA",
    "QF_ANIA",
    "QF_UFNIA",
    "BV",
];
// The status Rust's runtime reports when a panic escapes `main`.
const UNCAUGHT_PANIC_STATUS: u8 = 101;

fn solver_stack_size() -> io::Result<usize> {
    #[cfg(target_os = "linux")]
    {
        use std::os::raw::{c_int, c_ulong};

        #[repr(C)]
        struct Rlimit {
            current: c_ulong,
            maximum: c_ulong,
        }
        extern "C" {
            fn getrlimit(resource: c_int, limit: *mut Rlimit) -> c_int;
        }
        const RLIMIT_STACK: c_int = 3;
        let mut limit = Rlimit {
            current: 0,
            maximum: 0,
        };
        // getrlimit writes the two unsigned-long fields of Linux's struct rlimit.
        if unsafe { getrlimit(RLIMIT_STACK, &mut limit) } != 0 {
            return Err(io::Error::last_os_error());
        }
        if limit.current != c_ulong::MAX {
            return Ok(SOLVER_STACK_BYTES.max(limit.current as usize));
        }
    }
    Ok(SOLVER_STACK_BYTES)
}

struct Arguments {
    path: Option<PathBuf>,
    proof_output: Option<PathBuf>,
    config: SessionConfig,
    competition: bool,
    track: Option<CompetitionTrack>,
    capture_cli: bool,
    stats: bool,
    search_trace: Option<PathBuf>,
    search_trace_conflicts: Option<NonZeroU64>,
    process_started: Instant,
    incremental_time_scale: NonZeroU32,
    competition_time_limit: Duration,
}

struct IncrementalBudget {
    started: Instant,
    script_limit: Duration,
}

impl IncrementalBudget {
    fn new(started: Instant, script_limit: Duration) -> Self {
        Self {
            started,
            script_limit,
        }
    }

    #[allow(clippy::disallowed_methods, reason = "R B280")]
    fn timeout_at(&self, now: Instant) -> Duration {
        self.script_limit
            .saturating_sub(now.saturating_duration_since(self.started))
            / INCREMENTAL_REMAINING_DIVISOR
    }
}

enum Drain {
    NeedMore,
    Eof,
    Exit,
    InvalidInput,
}

#[derive(Default)]
struct ProtocolState {
    print_success: bool,
    produce_models: bool,
    start_mode: bool,
    timeout_millis: u64,
    proof_output: Option<PathBuf>,
    proof_check_seen: bool,
    stop_on_error: bool,
    print_stats: bool,
    profile: Option<TrackCommandProfile>,
    finite_input: bool,
    route: Option<ScriptRoute>,
    global_declarations: bool,
    ground_checks: bool,
    nonlinear_continuation: bool,
    uncertain: bool,
    incomplete_check: bool,
    incremental_budget: Option<IncrementalBudget>,
    incremental_budget_enabled: bool,
}

impl ProtocolState {
    fn for_input(options: &Arguments) -> Self {
        Self {
            stop_on_error: options.competition,
            print_stats: options.stats && !options.competition,
            profile: options.track.map(TrackCommandProfile::new),
            finite_input: options.path.is_some(),
            ground_checks: cfg!(feature = "certify")
                && options.track == Some(CompetitionTrack::SingleQuery),
            nonlinear_continuation: matches!(
                options.track,
                Some(CompetitionTrack::SingleQuery | CompetitionTrack::ModelValidation)
            ),
            incremental_budget: (options.track == Some(CompetitionTrack::Incremental)).then(|| {
                IncrementalBudget::new(
                    options.process_started,
                    options.competition_time_limit / options.incremental_time_scale.get(),
                )
            }),
            ..Self::new(options.proof_output.as_deref())
        }
    }

    fn new(proof_output: Option<&Path>) -> Self {
        Self {
            print_success: false,
            produce_models: false,
            start_mode: true,
            timeout_millis: 0,
            proof_output: proof_output.map(Path::to_path_buf),
            proof_check_seen: false,
            stop_on_error: false,
            print_stats: false,
            profile: None,
            finite_input: false,
            route: None,
            global_declarations: false,
            ground_checks: false,
            nonlinear_continuation: false,
            uncertain: false,
            incomplete_check: false,
            incremental_budget: None,
            incremental_budget_enabled: false,
        }
    }

    fn reset_protocol(&mut self) {
        self.print_success = false;
        self.produce_models = false;
        self.start_mode = true;
        self.timeout_millis = 0;
        self.global_declarations = false;
        self.uncertain = false;
        self.incomplete_check = false;
        self.incremental_budget_enabled = false;
    }

    #[allow(clippy::disallowed_methods, reason = "R B281")]
    fn check_limits(&self) -> CheckLimits {
        CheckLimits {
            timeout: (self.timeout_millis != 0).then(|| Duration::from_millis(self.timeout_millis)),
            cancellation: None,
        }
    }

    fn limits_for(&self, form: Node<'_>) -> CheckLimits {
        let mut limits = self.check_limits();
        if let Some(budget) = &self.incremental_budget {
            if self.incremental_budget_enabled && is_check_command(form) {
                #[allow(clippy::disallowed_methods, reason = "R B282")]
                let cap = budget.timeout_at(Instant::now());
                limits.timeout = Some(limits.timeout.map_or(cap, |existing| existing.min(cap)));
            }
        }
        limits
    }
}

fn incremental_budget_logic(form: Node<'_>) -> bool {
    let NodeKind::List(items) = form.kind() else {
        return false;
    };
    if items.len() != 2 {
        return false;
    }
    let mut items = items.iter();
    let command = items.next().expect("two fields");
    let logic = items.next().expect("two fields");
    matches!(command.kind(), NodeKind::Atom(token)
        if matches!(token.kind(), TokenKind::Reserved | TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
            && token.text() == "set-logic")
        && matches!(logic.kind(), NodeKind::Atom(token)
            if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
                && INCREMENTAL_BUDGET_LOGICS.contains(&token.text()))
}

fn is_check_command(form: Node<'_>) -> bool {
    match form.kind() {
        NodeKind::List(items) => items.first().is_some_and(|head| {
            matches!(head.kind(), NodeKind::Atom(token)
                if matches!(token.kind(), TokenKind::Reserved | TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
                    && matches!(token.text(), "check-sat" | "check-sat-assuming"))
        }),
        _ => false,
    }
}

fn global_declarations_option(form: Node<'_>) -> Option<bool> {
    let NodeKind::List(items) = form.kind() else {
        return None;
    };
    if items.len() != 3 {
        return None;
    }
    let mut items = items.iter();
    fn atom(node: Node<'_>, kind: TokenKind) -> Option<&str> {
        match node.kind() {
            NodeKind::Atom(token) if token.kind() == kind => Some(token.text()),
            _ => None,
        }
    }
    if atom(items.next()?, TokenKind::Reserved)? != "set-option"
        || atom(items.next()?, TokenKind::Keyword)? != ":global-declarations"
    {
        return None;
    }
    match atom(items.next()?, TokenKind::SimpleSymbol)? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

fn is_reason_unknown(form: Node<'_>) -> bool {
    matches!(form.kind(), NodeKind::List(items) if items.len() == 2 && items.iter().nth(1).is_some_and(|item| matches!(item.kind(), NodeKind::Atom(token) if token.text() == ":reason-unknown")))
}

fn render_expr(form: &SExpr) -> String {
    enum Part<'a> {
        Expr(&'a SExpr),
        Separator,
        Close,
    }
    let mut output = String::new();
    let mut pending = vec![Part::Expr(form)];
    while let Some(part) = pending.pop() {
        match part {
            Part::Expr(expr) => match &expr.kind {
                SExprKind::Atom(token) => match token.kind {
                    TokenKind::QuotedSymbol => {
                        output.push('|');
                        output.push_str(&token.text);
                        output.push('|');
                    }
                    TokenKind::String => {
                        output.push('"');
                        output.push_str(&token.text.replace('"', "\"\""));
                        output.push('"');
                    }
                    _ => output.push_str(&token.text),
                },
                SExprKind::List(items) => {
                    output.push('(');
                    pending.push(Part::Close);
                    for (index, item) in items.iter().enumerate().rev() {
                        pending.push(Part::Expr(item));
                        if index > 0 {
                            pending.push(Part::Separator);
                        }
                    }
                }
            },
            Part::Separator => output.push(' '),
            Part::Close => output.push(')'),
        }
    }
    output
}

fn model_error(output: &mut impl Write, error: ModelAccessError) -> io::Result<()> {
    protocol_error(output, &format!("model access error: {error:?}"))
}

fn model_response(
    output: &mut impl Write,
    model: Result<String, ModelAccessError>,
) -> io::Result<bool> {
    match model {
        Ok(model) => {
            response(output, &model)?;
            Ok(true)
        }
        Err(error) => {
            model_error(output, error)?;
            Ok(false)
        }
    }
}

fn usage() -> &'static str {
    "Usage: axiom-smt [--proofs] [--proof-output=PATH] [--competition[=<track>]] [--stats] [FILE]\n       axiom-smt --capture-cli [--proofs] [FILE]\n       axiom-smt --help | --version\n\nWithout FILE, read an incremental SMT-LIB 2.6 QF_UF or QF_AX stream from stdin.\n--proofs requests original proofs at session creation and reset (requires a proofs-enabled build); get-proof is unsupported.\n--proof-output writes one validation-only Alethe certificate to a predeclared file after UNSAT.\n--competition suppresses diagnostics on stderr and stops at the first failed command.\n--competition=<track> enforces single-query, incremental, model-validation, or parallel commands.\n--competition-time-limit-ms=N overrides the total-resource assumption for Incremental and Unsat Core.\n--stats writes each check's get-info :all-statistics response to stderr outside competition mode.\n--capture-cli emits a versioned input/check record without solving.\n--search-trace=PATH writes a hash of the SAT search trace to PATH; stdout and stderr are unchanged.\n--search-trace-conflicts=N ends that trace after N conflicts while solving continues.\nSee README.md for the exact selected command, operator, option, and info profile.\n"
}

fn arguments(args: impl IntoIterator<Item = OsString>) -> Result<Arguments, String> {
    #[allow(clippy::disallowed_methods, reason = "R B284")]
    let process_started = Instant::now();
    let mut path = None;
    let mut proof_output = None;
    let mut config = SessionConfig::default();
    let mut competition = false;
    let mut track = None;
    let mut capture_cli = false;
    let mut stats = false;
    let mut search_trace = None;
    let mut search_trace_conflicts = None;
    let mut incremental_time_scale = None;
    let mut competition_time_limit = None;
    for arg in args {
        if arg == "--proofs" {
            config.proof_mode = ProofMode::Enabled;
        } else if arg == "--competition" {
            if track.is_some() {
                return Err(String::from("expected one competition mode"));
            }
            competition = true;
        } else if let Some(value) = arg
            .to_str()
            .and_then(|arg| arg.strip_prefix("--competition="))
        {
            if competition {
                return Err(String::from("expected one competition mode"));
            }
            unsat_core_track::admit! { value, track; track = Some(match value {
                "single-query" => CompetitionTrack::SingleQuery,
                "incremental" => CompetitionTrack::Incremental,
                "model-validation" => CompetitionTrack::ModelValidation,
                "parallel" => CompetitionTrack::Parallel,
                _ => return Err(String::from("invalid competition track")),
            }); }
            competition = true;
        } else if let Some(value) = arg
            .to_str()
            .and_then(|arg| arg.strip_prefix("--incremental-time-scale="))
        {
            let scale = value
                .parse::<NonZeroU32>()
                .map_err(|_| String::from("expected a positive incremental time scale"))?;
            if incremental_time_scale.replace(scale).is_some() {
                return Err(String::from("expected one incremental time scale"));
            }
        } else if let Some(value) = arg
            .to_str()
            .and_then(|arg| arg.strip_prefix("--competition-time-limit-ms="))
        {
            let millis = value
                .parse::<NonZeroU64>()
                .map_err(|_| String::from("expected a positive competition time limit"))?;
            #[allow(
                clippy::disallowed_methods,
                reason = "Caller-selected track allowance."
            )]
            let limit = Duration::from_millis(millis.get());
            if competition_time_limit.replace(limit).is_some() {
                return Err(String::from("expected one competition time limit"));
            }
        } else if arg == "--stats" {
            stats = true;
        } else if let Some(value) = arg.to_string_lossy().strip_prefix("--search-trace=") {
            if value.is_empty() || search_trace.replace(PathBuf::from(value)).is_some() {
                return Err(String::from("expected one nonempty --search-trace path"));
            }
        } else if let Some(value) = arg
            .to_str()
            .and_then(|arg| arg.strip_prefix("--search-trace-conflicts="))
        {
            let conflicts = value
                .parse::<NonZeroU64>()
                .map_err(|_| String::from("expected a positive search trace conflict count"))?;
            if search_trace_conflicts.replace(conflicts).is_some() {
                return Err(String::from("expected one search trace conflict count"));
            }
        } else if arg == "--capture-cli" {
            capture_cli = true;
        } else if let Some(value) = arg.to_string_lossy().strip_prefix("--proof-output=") {
            if value.is_empty() || proof_output.replace(PathBuf::from(value)).is_some() {
                return Err(String::from("expected one nonempty --proof-output path"));
            }
        } else if arg.to_string_lossy().starts_with('-') {
            return Err(format!("unrecognized option {}", arg.to_string_lossy()));
        } else if path.replace(PathBuf::from(arg)).is_some() {
            return Err(String::from("expected at most one input file"));
        }
    }
    if track.is_some() && capture_cli {
        return Err(String::from("competition tracks require solving"));
    }
    if search_trace.is_some() && capture_cli {
        return Err(String::from("--search-trace requires solving"));
    }
    if search_trace_conflicts.is_some() && search_trace.is_none() {
        return Err(String::from(
            "--search-trace-conflicts requires --search-trace",
        ));
    }
    if incremental_time_scale.is_some() && track != Some(CompetitionTrack::Incremental) {
        return Err(String::from(
            "incremental time scale requires the incremental track",
        ));
    }
    if competition_time_limit.is_some()
        && !matches!(
            track,
            Some(CompetitionTrack::Incremental | CompetitionTrack::UnsatCore)
        )
    {
        return Err(String::from(
            "competition time limit requires Incremental or Unsat Core",
        ));
    }
    if proof_output.is_some() && (config.proof_mode != ProofMode::Enabled || capture_cli) {
        return Err(String::from(
            "--proof-output requires --proofs without --capture-cli",
        ));
    }
    #[cfg(not(feature = "proofs"))]
    if proof_output.is_some() {
        return Err(String::from(
            "--proof-output requires a proofs-enabled build",
        ));
    }
    Ok(Arguments {
        path,
        proof_output,
        config,
        competition,
        track,
        capture_cli,
        stats,
        search_trace,
        search_trace_conflicts,
        process_started,
        incremental_time_scale: incremental_time_scale.unwrap_or(NonZeroU32::MIN),
        competition_time_limit: competition_time_limit.unwrap_or(DEFAULT_COMPETITION_TIME_LIMIT),
    })
}

fn diagnostic(message: &str, competition: bool) {
    if !competition {
        eprintln!("axiom-smt: {message}");
    }
}

fn protocol_error(output: &mut impl Write, message: &str) -> io::Result<()> {
    let escaped = message
        .chars()
        .map(|ch| match ch {
            '\n' | '\r' | '\t' => ' ',
            other => other,
        })
        .collect::<String>()
        .replace('"', "\"\"");
    writeln!(output, "(error \"{escaped}\")")?;
    output.flush()
}

fn reader_error(output: &mut impl Write, error: &ReadError) -> io::Result<()> {
    protocol_error(
        output,
        &format!(
            "{}:{}-{}: malformed input: {:?}",
            error.span.source, error.span.start, error.span.end, error.kind
        ),
    )
}

fn command_error(output: &mut impl Write, error: &CommandError) -> io::Result<()> {
    if matches!(
        error.kind,
        CommandErrorKind::Session(SessionError::InternalCapture(_))
    ) {
        return check_error(output, CheckError::Internal(CheckPhase::Capture));
    }
    if matches!(
        error.kind,
        CommandErrorKind::UnsupportedCommand(_)
            | CommandErrorKind::UnsupportedOption(_)
            | CommandErrorKind::UnsupportedInfo(_)
    ) {
        return response(output, "unsupported");
    }
    protocol_error(
        output,
        &format!(
            "{}:{}-{}: input error: {:?}",
            error.span.source, error.span.start, error.span.end, error.kind
        ),
    )
}

fn response(output: &mut impl Write, value: &str) -> io::Result<()> {
    writeln!(output, "{value}")?;
    output.flush()
}

fn success(output: &mut impl Write, state: &ProtocolState) -> io::Result<()> {
    if state.print_success {
        response(output, "success")?;
    }
    Ok(())
}

fn unknown_reason(reason: UnknownReason) -> &'static str {
    match reason {
        UnknownReason::IncompleteReasoning => "incomplete",
        UnknownReason::Array(_) => "array-reduction-incomplete",
        UnknownReason::CertificateRejected => "certificate-rejected",
        UnknownReason::InternalFault(_) => "internal-error",
        UnknownReason::Stopped(StopReason::TimedOut) => "timeout",
        UnknownReason::Stopped(StopReason::Cancelled) => "cancelled",
        UnknownReason::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory)) => "memout",
        UnknownReason::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps | ResourceKind::Conflicts | ResourceKind::IdentityCapacity,
        )) => "resourceout",
    }
}

fn check_error(output: &mut impl Write, error: CheckError) -> io::Result<()> {
    let message = match error {
        CheckError::Input(cause) => format!("check input error: {cause:?}"),
        CheckError::Internal(phase) => format!("internal solver error: {phase:?}"),
        CheckError::Unusable(_) => String::from("session unusable; use (reset)"),
        CheckError::OriginalProofUnavailable => String::from("original proof unavailable"),
    };
    protocol_error(output, &message)
}

fn status_response(output: &mut impl Write, status: CheckStatus) -> io::Result<()> {
    let line: &[u8] = match status {
        CheckStatus::Sat => b"sat\n",
        CheckStatus::Unsat => b"unsat\n",
        CheckStatus::Unknown(_) => b"unknown\n",
    };
    output.write_all(line)?;
    output.flush()
}

fn check_response(
    output: &mut impl Write,
    result: Result<CheckStatus, CheckError>,
    had_error: &mut bool,
) -> io::Result<()> {
    match result {
        Ok(status) => {
            status_response(output, status)?;
            *had_error |= matches!(
                status,
                CheckStatus::Unknown(UnknownReason::InternalFault(_))
            );
        }
        Err(error) => {
            check_error(output, error)?;
            *had_error = true;
        }
    }
    Ok(())
}

fn reason_unknown_response(
    output: &mut impl Write,
    status: Option<CheckStatus>,
) -> io::Result<bool> {
    match status {
        Some(CheckStatus::Unknown(reason)) => {
            response(
                output,
                &format!("(:reason-unknown {})", unknown_reason(reason)),
            )?;
            Ok(true)
        }
        _ => {
            protocol_error(output, ":reason-unknown requires a current unknown result")?;
            Ok(false)
        }
    }
}

fn observe_accepted(
    capture: &mut Option<&mut Capture>,
    form: Option<&Node<'_>>,
    before: u64,
    session: &Session,
    applied: Option<AppliedCommand>,
) {
    if let (Some(capture), Some(form)) = (capture.as_deref_mut(), form) {
        if let Err(error) = capture.accepted(form, before, session, applied, "") {
            capture.gap("accepted-record", &error);
        }
    }
}

fn observe_prepared(
    capture: &mut Capture,
    form: &Node<'_>,
    before: u64,
    session: &Session,
    prepared: &PreparedCheck,
) {
    if let Some(snapshot) = prepared.snapshot() {
        if let Err(error) = capture.check(form, before, snapshot) {
            capture.gap("check-record", &error);
        }
    } else {
        let reason = prepared
            .stop_reason()
            .map_or(String::from("missing snapshot"), |reason| {
                format!("{reason:?}")
            });
        if let Err(error) = capture.stopped(form, before, session.query_generation(), &reason) {
            capture.gap("stopped-record", &error);
        }
    }
}

fn competition_request<T>(competition: bool, request: impl FnOnce() -> T) -> io::Result<T> {
    if !competition {
        return Ok(request());
    }
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(request)) {
        Ok(result) => Ok(result),
        Err(payload) => {
            // A custom panic payload can panic again in Drop.
            std::mem::forget(payload);
            Err(io::Error::other("request failed"))
        }
    }
}

#[cfg(feature = "proofs")]
fn write_proof(session: &Session, path: &Path, competition: bool) -> io::Result<()> {
    let metadata = std::fs::symlink_metadata(path)?;
    if !metadata.file_type().is_file() || metadata.len() != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "proof destination must be an empty predeclared regular file",
        ));
    }
    let mut file = OpenOptions::new().write(true).open(path)?;
    let result = competition_request(competition, || {
        session.write_current_unsat_proof(&mut file)?;
        #[cfg(feature = "test-panic-injection")]
        panic_injection::inject("proof-export");
        file.flush()?;
        file.sync_all()
    })
    .and_then(|result| result);
    if result.is_err() {
        let _ = file.set_len(0);
        let _ = file.sync_all();
    }
    result
}

/// Capture records, original proofs and named-core checking replay assertion sources.
fn source_records(capturing: bool, config: SessionConfig) -> SourceRecords {
    if capturing || config.proof_mode == ProofMode::Enabled {
        SourceRecords::Retained
    } else {
        SourceRecords::Omitted
    }
}

/// Answers `form` on the script route when the route takes it, and returns whether it did. Out of
/// line, so the read loop's frame does not grow for every form.
#[inline(never)]
fn route_form(
    form: Node<'_>,
    config: SessionConfig,
    output: &mut impl Write,
    had_error: &mut bool,
    state: &mut ProtocolState,
    pending: &mut Option<PendingTransition>,
    runtime: Option<axiom_smt::__runtime::RuntimeResources>,
) -> io::Result<bool> {
    if !script_route::takes(&state.route, form) {
        return Ok(false);
    }
    if !state.produce_models
        && script_route::serves_models(&state.route)
        && script_route::reads_model(form)
    {
        *had_error = true;
        protocol_error(output, ":produce-models is false")?;
        return Ok(true);
    }
    let (start_mode, limits) = (state.start_mode, state.limits_for(form));
    if state.stop_on_error {
        let validation = competition_request(true, || {
            script_route::validate_command(&state.route, form, &limits, runtime.clone())
        })?;
        if let Err(message) = validation {
            *had_error = true;
            protocol_error(output, &message)?;
            return Ok(true);
        }
    }
    script_route::set_global_declarations(&mut state.route, state.global_declarations);
    script_route::set_ground_checks(&mut state.route, state.ground_checks);
    let cores = unsat_core_track::route_cores(state);
    let Some(reply) = competition_request(state.stop_on_error, || {
        script_route::serve_with_core_limits(
            &mut state.route,
            form,
            start_mode,
            config.proof_mode,
            &limits,
            runtime.clone(),
            cores.as_ref(),
        )
    })?
    else {
        return Ok(false);
    };
    let reply = match reply {
        Reply::Status(CheckStatus::Unsat) if unsat_core_track::guarded() => {
            Reply::Status(unsat_core_track::prepare_route(state, runtime))
        }
        reply => reply,
    };
    if state.nonlinear_continuation && classify(form) == CommandClass::SetLogic {
        script_route::set_nonlinear_continuation(&mut state.route, true);
    }
    if state.start_mode
        && state.incremental_budget.is_some()
        && classify(form) == CommandClass::SetLogic
    {
        script_route::set_incremental_reuse(&mut state.route, true);
    }
    if (script_route::changes_assertions(form)
        || (classify(form) == CommandClass::SetLogic && state.route.is_none()))
        && matches!(reply, Reply::Refused(_) | Reply::Internal(_))
    {
        state.uncertain = true;
    }
    script_reply(output, state, had_error, form, reply)?;
    if !*had_error {
        if let (Some(profile), Some(pending)) = (&mut state.profile, pending.take()) {
            profile
                .commit(pending)
                .map_err(|_| io::Error::other("profile commit failed"))?;
        }
    }
    Ok(true)
}

/// Prints the reply of a script route.
fn script_reply(
    output: &mut impl Write,
    state: &mut ProtocolState,
    had_error: &mut bool,
    form: Node<'_>,
    reply: Reply,
) -> io::Result<()> {
    match reply {
        Reply::Success => {
            if state.start_mode {
                state.incremental_budget_enabled = incremental_budget_logic(form);
            }
            state.start_mode = false;
            success(output, state)
        }
        Reply::Status(status) => status_response(output, status),
        Reply::Core(names) => response(output, &format!("({})", names.join(" "))),
        Reply::Internal(error) => {
            *had_error = true;
            protocol_error(output, &format!("internal solver error: {error}"))
        }
        Reply::Refused(message) => {
            *had_error = true;
            protocol_error(output, &message)
        }
        Reply::ReasonUnknown(status) => {
            *had_error |= !reason_unknown_response(output, status)?;
            Ok(())
        }
        Reply::Model(text) => {
            writeln!(output, "{text}")?;
            output.flush()
        }
        Reply::Values(values) => {
            let terms = match form.kind() {
                NodeKind::List(items) => items.iter().nth(1).map(|terms| terms.kind()),
                _ => None,
            };
            let Some(NodeKind::List(terms)) = terms else {
                *had_error = true;
                return protocol_error(output, "get-value takes a non-empty list of terms");
            };
            let pairs: Vec<String> = terms
                .iter()
                .zip(values)
                .map(|(term, value)| format!("({} {value})", render_expr(&term.to_sexpr())))
                .collect();
            writeln!(output, "({})", pairs.join(" "))?;
            output.flush()
        }
    }
}

/// Answers a check on an unusable session with the session's refusal, and returns whether `form`
/// was such a check. The certify build's read loop also carries the named-core hooks, so there
/// this check stays out of line: the loop's frame, which a deeply nested form's rejection runs
/// beneath, then holds none of its temporaries. Other builds keep the check in the loop.
#[cfg(feature = "certify")]
#[inline(never)]
fn unusable_check(
    form: Node<'_>,
    session: &mut Session,
    state: &ProtocolState,
    output: &mut impl Write,
    had_error: &mut bool,
) -> io::Result<bool> {
    let is_check = match form.kind() {
        NodeKind::List(items) => items.iter().next().is_some_and(|head| {
            matches!(head.kind(), NodeKind::Atom(token)
                if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
                    && matches!(token.text(), "check-sat" | "check-sat-assuming"))
        }),
        _ => false,
    };
    if is_check {
        check_response(
            output,
            session.check(&[], state.limits_for(form)),
            had_error,
        )?;
    }
    Ok(is_check)
}

fn select_logic(
    session: &mut Session,
    logic: Logic,
    config: SessionConfig,
    output: &mut impl Write,
) -> io::Result<bool> {
    if logic == Logic::QfAx {
        // The Unsat Core track's header sets `:produce-unsat-cores` before the logic, so the
        // option outlives the reset that selects it.
        #[cfg(feature = "certify")]
        let cores = session.produce_unsat_cores();
        let reset = session.reset_with_config(SessionConfig { logic, ..config });
        #[cfg(feature = "certify")]
        let reset = reset.and_then(|()| session.set_produce_unsat_cores(cores));
        if let Err(error) = reset {
            protocol_error(output, &format!("set-logic: {error:?}"))?;
            return Ok(false);
        }
    }
    Ok(true)
}

fn execute_cli_node(
    session: &mut Session,
    root: Node<'_>,
    limits: CheckLimits,
    config: SessionConfig,
    records: SourceRecords,
    start_mode: bool,
) -> Result<CommandOutcomeKind, CommandError> {
    if start_mode || session.config().logic == Logic::QfAx {
        return execute_node(session, root, limits, config, records);
    }
    match execute_uf_node(session, root, limits, config, records) {
        Err(error) if matches!(&error.kind, CommandErrorKind::UnsupportedLogic(logic) if logic == "QF_AX") =>
        {
            // A set-logic request never reads check limits.
            execute_node(session, root, CheckLimits::default(), config, records)
        }
        result => result,
    }
}

// Rejection-reporting temporaries must not occupy drain's frame during elaboration.
#[inline(never)]
fn report_rejection(
    capture: Option<&mut Capture>,
    form: Option<&Node<'_>>,
    before: u64,
    error: &CommandError,
    output: &mut impl Write,
) -> io::Result<()> {
    if let (Some(capture), Some(form)) = (capture, form) {
        if let Err(failure) = capture.rejected(form, error, before) {
            capture.gap("rejected-record", &failure);
        }
    }
    command_error(output, error)
}

fn drain(
    reader: &mut FormReader,
    session: &mut Session,
    config: SessionConfig,
    output: &mut impl Write,
    had_error: &mut bool,
    state: &mut ProtocolState,
    mut capture: Option<&mut Capture>,
) -> io::Result<Drain> {
    loop {
        // A later check would answer for a weakened problem.
        if *had_error && state.stop_on_error {
            return Ok(Drain::InvalidInput);
        }
        let form = match reader.advance() {
            Ok(ReadOutcome::Item(())) => reader.form().expect("a form was just read"),
            Ok(ReadOutcome::NeedMore) => return Ok(Drain::NeedMore),
            Ok(ReadOutcome::Eof) => return Ok(Drain::Eof),
            Err(error) => {
                if let Some(capture) = capture.as_deref_mut() {
                    capture.reader_gap("reader-error", &error);
                }
                reader_error(output, &error)?;
                return Ok(Drain::InvalidInput);
            }
        };
        if state.stop_on_error {
            if let Err(error) = axiom_smt::command::validate_shape(form) {
                command_error(output, &error)?;
                *had_error = true;
                return Ok(Drain::InvalidInput);
            }
        }
        let mut pending = if let Some(profile) = &state.profile {
            let class = classify(form);
            // A script route that serves models answers for its own model.
            let artifact_available = class != CommandClass::GetModel
                || (state.produce_models
                    && (script_route::serves_models(&state.route)
                        || session.current_model_handle().is_some()));
            match profile.preflight(class) {
                Ok(pending) if artifact_available => Some(pending),
                _ => {
                    protocol_error(output, "command failed")?;
                    *had_error = true;
                    return Ok(Drain::InvalidInput);
                }
            }
        } else {
            None
        };
        if capture.is_none() {
            if let Some(enabled) = global_declarations_option(form) {
                if state.start_mode {
                    state.global_declarations = enabled;
                    success(output, state)?;
                } else {
                    protocol_error(output, ":global-declarations is a start-mode option")?;
                    *had_error = true;
                }
                continue;
            }
            if state.global_declarations
                && state.route.is_none()
                && !script_route::takes(&state.route, form)
                && (script_route::changes_assertions(form)
                    || matches!(
                        classify(form),
                        CommandClass::CheckSat | CommandClass::CheckSatAssuming
                    ))
            {
                state.uncertain = true;
            }
            if state.uncertain {
                match classify(form) {
                    CommandClass::CheckSat | CommandClass::CheckSatAssuming => {
                        state.incomplete_check = true;
                        status_response(
                            output,
                            CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
                        )?;
                        continue;
                    }
                    CommandClass::GetInfo if state.incomplete_check && is_reason_unknown(form) => {
                        response(output, "(:reason-unknown incomplete)")?;
                        continue;
                    }
                    CommandClass::GetModel
                    | CommandClass::GetValue
                    | CommandClass::GetUnsatCore
                    | CommandClass::GetProof => {
                        protocol_error(
                            output,
                            "no current result after a failed state-changing command",
                        )?;
                        *had_error = true;
                        continue;
                    }
                    _ => {}
                }
            }
        }
        // The route opens only in start mode, so past it a closed route looks at no form.
        if capture.is_none()
            && (state.route.is_some() || state.start_mode)
            && route_form(
                form,
                config,
                output,
                had_error,
                state,
                &mut pending,
                session.runtime_resources(),
            )?
        {
            continue;
        }
        #[cfg(feature = "certify")]
        if capture.is_none()
            && session.is_unusable()
            && unusable_check(form, session, state, output, had_error)?
        {
            continue;
        }
        #[cfg(not(feature = "certify"))]
        if capture.is_none() && session.is_unusable() {
            let is_check = match form.kind() {
                NodeKind::List(items) => items.iter().next().is_some_and(|head| {
                    matches!(head.kind(), NodeKind::Atom(token)
                        if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
                            && matches!(token.text(), "check-sat" | "check-sat-assuming"))
                }),
                _ => false,
            };
            if is_check {
                check_response(
                    output,
                    session.check(&[], state.limits_for(form)),
                    had_error,
                )?;
                continue;
            }
        }
        let capture_form = capture.as_ref().map(|_| form);
        unsat_core_track::serve_before! { form, session, state, output, had_error; let before = if capture.is_some() {
            session.query_generation()
        } else {
            0
        }; }
        let retain_sources =
            capture.is_some() || (cfg!(feature = "certify") && session.produce_unsat_cores());
        #[allow(clippy::disallowed_methods, reason = "R B285")]
        let check_started = (state.timeout_millis != 0 && classify(form) == CommandClass::CheckSat)
            .then(Instant::now);
        let native_generation = state.route.as_ref().map(|_| session.query_generation());
        let outcome = match competition_request(state.stop_on_error, || {
            execute_cli_node(
                session,
                form,
                state.limits_for(form),
                config,
                source_records(retain_sources, config),
                state.start_mode,
            )
        })? {
            Ok(outcome) => outcome,
            Err(error) => {
                script_route::native_rejected(&mut state.route, form);
                state.uncertain |= matches!(error.kind, CommandErrorKind::UnsupportedLogic(_));
                report_rejection(
                    capture.as_deref_mut(),
                    capture_form.as_ref(),
                    before,
                    &error,
                    output,
                )?;
                *had_error = true;
                continue;
            }
        };
        script_route::native_accepted(
            &mut state.route,
            form,
            native_generation.is_some_and(|before| before != session.query_generation()),
        );
        if let Some(capture) = capture.as_deref_mut() {
            let form = capture_form.as_ref().expect("capture form");
            match &outcome {
                CommandOutcomeKind::Request(
                    CommandRequest::GetModel
                    | CommandRequest::GetValue(_)
                    | CommandRequest::GetValueReadback(_)
                    | CommandRequest::GetInfo(InfoFlag::ReasonUnknown | InfoFlag::AllStatistics),
                ) => {
                    if let Err(error) = capture.result_dependent(form, before) {
                        capture.gap("result-request", &error);
                    }
                    continue;
                }
                CommandOutcomeKind::Request(
                    CommandRequest::SetLogic(_)
                    | CommandRequest::Check(_)
                    | CommandRequest::SetOption(OptionSetting::ProduceModels(_))
                    | CommandRequest::SetOption(OptionSetting::GlobalDeclarationsFalse),
                )
                | CommandOutcomeKind::Applied(_) => {}
                CommandOutcomeKind::Request(_) => {
                    if let Err(error) = capture.accepted(form, before, session, None, "") {
                        capture.gap("request-record", &error);
                    }
                }
            }
        }
        match outcome {
            CommandOutcomeKind::Applied(applied) => {
                unsat_core_track::record_before! { form, Some(applied); }
                if applied == AppliedCommand::Reset {
                    state.reset_protocol();
                } else if applied != AppliedCommand::ResetAssertions {
                    state.start_mode = false;
                }
                observe_accepted(
                    &mut capture,
                    capture_form.as_ref(),
                    before,
                    session,
                    Some(applied),
                );
                success(output, state)?;
            }
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                if state.start_mode {
                    if state.global_declarations {
                        protocol_error(
                            output,
                            ":global-declarations true is not available for this logic",
                        )?;
                        state.uncertain = true;
                        *had_error = true;
                        continue;
                    }
                    if !select_logic(session, logic, config, output)? {
                        *had_error = true;
                        continue;
                    }
                    if let Err(error) =
                        bit_vector_cli::select_logic(session, logic, &mut capture, &form, before)
                    {
                        protocol_error(output, &error)?;
                        *had_error = true;
                        continue;
                    }
                    unsat_core_track::record_before! { form, None; }
                    state.incremental_budget_enabled = incremental_budget_logic(form);
                    state.start_mode = false;
                    observe_accepted(&mut capture, capture_form.as_ref(), before, session, None);
                    success(output, state)?;
                } else {
                    if let (Some(capture), Some(form)) =
                        (capture.as_deref_mut(), capture_form.as_ref())
                    {
                        capture.rejected_dispatch(
                            form,
                            before,
                            "set-logic is a start-mode command",
                        );
                    }
                    protocol_error(output, "set-logic is a start-mode command")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetInfo(_)) => success(output, state)?,
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                unsat_core_track::capture_before! { prepared, form; state.start_mode = false; }
                if let Some(capture) = capture.as_deref_mut() {
                    let form = capture_form.as_ref().expect("capture form");
                    observe_prepared(capture, form, before, session, &prepared);
                    continue;
                }
                if state.proof_output.is_some()
                    && std::mem::replace(&mut state.proof_check_seen, true)
                {
                    protocol_error(output, "--proof-output accepts one check per process")?;
                    *had_error = true;
                    continue;
                }
                let refutation_source = if state.route.is_some()
                    && classify(form) == CommandClass::CheckSat
                    && config.proof_mode == ProofMode::Disabled
                    && state.proof_output.is_none()
                    && !session.produce_unsat_cores()
                {
                    prepared
                        .snapshot()
                        .filter(|source| {
                            script_route::needs_native_refutation(&state.route, source)
                        })
                        .cloned()
                } else {
                    None
                };
                let (result, panicked) = if state.stop_on_error {
                    session.check_prepared_competition(prepared)
                } else {
                    (session.check_prepared(prepared), false)
                };
                match result {
                    Ok(mut status) => {
                        if matches!(status, CheckStatus::Unknown(_))
                            && classify(form) == CommandClass::CheckSat
                            && config.proof_mode == ProofMode::Disabled
                            && state.proof_output.is_none()
                            && !session.produce_unsat_cores()
                        {
                            let limits = state.check_limits();
                            #[allow(clippy::disallowed_methods, reason = "R B286")]
                            let elapsed = check_started
                                .map(|started| started.elapsed())
                                .unwrap_or_default();
                            if competition_request(state.stop_on_error, || {
                                script_route::refute_native_prefix(
                                    &mut state.route,
                                    refutation_source.as_ref(),
                                    &limits,
                                    elapsed,
                                    session.runtime_resources(),
                                )
                            })? {
                                status = CheckStatus::Unsat;
                            }
                        }
                        let status = unsat_core_track::prepare(session, state, status);
                        #[cfg(feature = "proofs")]
                        if status == CheckStatus::Unsat {
                            if let Some(path) = state.proof_output.as_deref() {
                                write_proof(session, path, state.stop_on_error)?;
                            }
                        }
                        check_response(output, Ok(status), had_error)?;
                        if state.print_stats {
                            if let Some(stats) = session.check_stats() {
                                eprintln!("{stats}");
                            }
                        }
                    }
                    Err(error) => {
                        check_response(output, Err(error), had_error)?;
                    }
                }
                if state.stop_on_error && session.competition_memory_rebuild_failed() {
                    return Err(io::Error::other("rebuild stopped"));
                }
                if panicked {
                    competition_request(true, || session.rebuild_after_check_panic())?
                        .map_err(|_| io::Error::other("rebuild failed"))?;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::ProduceModels(enabled),
            )) => {
                if state.start_mode {
                    state.produce_models = enabled;
                    observe_accepted(&mut capture, capture_form.as_ref(), before, session, None);
                    success(output, state)?;
                } else {
                    if let (Some(capture), Some(form)) =
                        (capture.as_deref_mut(), capture_form.as_ref())
                    {
                        capture.rejected_dispatch(
                            form,
                            before,
                            ":produce-models is a start-mode option",
                        );
                    }
                    protocol_error(output, ":produce-models is a start-mode option")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::PrintSuccess(enabled),
            )) => {
                state.print_success = enabled;
                success(output, state)?;
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::GlobalDeclarationsFalse,
            )) => {
                if state.start_mode {
                    observe_accepted(&mut capture, capture_form.as_ref(), before, session, None);
                    success(output, state)?;
                } else {
                    if let (Some(capture), Some(form)) =
                        (capture.as_deref_mut(), capture_form.as_ref())
                    {
                        capture.rejected_dispatch(
                            form,
                            before,
                            ":global-declarations is a start-mode option",
                        );
                    }
                    protocol_error(output, ":global-declarations is a start-mode option")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::TimeoutMillis(millis),
            )) => {
                state.timeout_millis = millis;
                success(output, state)?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetOption(OptionName::PrintSuccess)) => {
                response(output, &state.print_success.to_string())?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetOption(OptionName::ProduceModels)) => {
                response(output, &state.produce_models.to_string())?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetOption(
                OptionName::GlobalDeclarations,
            )) => {
                response(output, &state.global_declarations.to_string())?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetOption(OptionName::Timeout)) => {
                response(output, &state.timeout_millis.to_string())?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetInfo(InfoFlag::Name)) => {
                response(output, "(:name \"axiom-smt\")")?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetInfo(InfoFlag::Version)) => {
                response(
                    output,
                    &format!("(:version \"{}\")", env!("CARGO_PKG_VERSION")),
                )?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetInfo(InfoFlag::ReasonUnknown)) => {
                *had_error |= !reason_unknown_response(output, session.check_status())?;
            }
            CommandOutcomeKind::Request(CommandRequest::GetInfo(InfoFlag::AllStatistics)) => {
                if let Some(stats) = session.check_stats() {
                    response(output, &stats.to_string())?;
                } else {
                    protocol_error(output, ":all-statistics requires a current check result")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::GetModel) => {
                if !state.produce_models {
                    protocol_error(output, ":produce-models is false")?;
                    *had_error = true;
                } else if let Some(handle) = session.current_model_handle() {
                    let model = competition_request(state.stop_on_error, || {
                        let model = session.serialize_model(handle);
                        #[cfg(feature = "test-panic-injection")]
                        panic_injection::inject("model");
                        model
                    })?;
                    *had_error |= !model_response(output, model)?;
                } else {
                    protocol_error(output, "no current sat model")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::GetValue(terms)) => {
                if !state.produce_models {
                    protocol_error(output, ":produce-models is false")?;
                    *had_error = true;
                } else if let Some(handle) = session.current_model_handle() {
                    let result = competition_request(state.stop_on_error, || {
                        terms
                            .iter()
                            .map(|source| {
                                let value = session.get_value(handle, source.term)?;
                                #[cfg(feature = "test-panic-injection")]
                                panic_injection::inject("value");
                                Ok(format!(
                                    "({} {})",
                                    render_expr(&source.original),
                                    session.serialize_value(handle, value)?
                                ))
                            })
                            .collect::<Result<Vec<_>, ModelAccessError>>()
                    })?;
                    match result {
                        Ok(pairs) => {
                            writeln!(output, "({})", pairs.join(" "))?;
                            output.flush()?;
                        }
                        Err(error) => {
                            model_error(output, error)?;
                            *had_error = true;
                        }
                    }
                } else {
                    protocol_error(output, "no current sat model")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::GetValueReadback(terms)) => {
                if !state.produce_models {
                    protocol_error(output, ":produce-models is false")?;
                    *had_error = true;
                } else if let Some(handle) = session.current_model_handle() {
                    let result = competition_request(state.stop_on_error, || {
                        terms
                            .iter()
                            .map(|source| {
                                #[cfg(feature = "test-panic-injection")]
                                panic_injection::inject("value-readback");
                                Ok(format!(
                                    "({} {})",
                                    render_expr(source),
                                    session.get_value_readback(handle, source)?
                                ))
                            })
                            .collect::<Result<Vec<_>, ModelAccessError>>()
                    })?;
                    match result {
                        Ok(pairs) => {
                            writeln!(output, "({})", pairs.join(" "))?;
                            output.flush()?;
                        }
                        Err(error) => {
                            model_error(output, error)?;
                            *had_error = true;
                        }
                    }
                } else {
                    protocol_error(output, "no current sat model")?;
                    *had_error = true;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::Exit) => {
                success(output, state)?;
                if let (Some(profile), Some(pending)) = (&mut state.profile, pending) {
                    profile
                        .commit(pending)
                        .map_err(|_| io::Error::other("profile commit failed"))?;
                    if !state.finite_input {
                        reader.finish();
                    }
                    return match reader.advance() {
                        Ok(ReadOutcome::NeedMore) if state.finite_input => Ok(Drain::NeedMore),
                        Ok(ReadOutcome::NeedMore | ReadOutcome::Eof) => Ok(Drain::Exit),
                        _ => {
                            protocol_error(output, "command failed")?;
                            *had_error = true;
                            Ok(Drain::InvalidInput)
                        }
                    };
                }
                return Ok(Drain::Exit);
            }
        }
        if !*had_error {
            if let (Some(profile), Some(pending)) = (&mut state.profile, pending) {
                profile
                    .commit(pending)
                    .map_err(|_| io::Error::other("profile commit failed"))?;
            }
        }
    }
}

fn run_stream(
    mut input: impl Read,
    source: &str,
    session: &mut Session,
    config: SessionConfig,
    output: &mut impl Write,
    mut state: ProtocolState,
) -> io::Result<bool> {
    let mut reader = FormReader::new(source);
    let mut buffer = [0; READ_BUFFER_BYTES];
    let mut had_error = false;
    loop {
        let count = match input.read(&mut buffer) {
            Ok(count) => count,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        if count == 0 {
            reader.finish();
        } else if let Err(error) = reader.feed(&buffer[..count]) {
            reader_error(output, &error)?;
            return Ok(false);
        }
        match drain(
            &mut reader,
            session,
            config,
            output,
            &mut had_error,
            &mut state,
            None,
        )? {
            Drain::NeedMore => continue,
            Drain::Eof | Drain::Exit => {
                if let Some(profile) = &state.profile {
                    if profile.finish().is_err() {
                        protocol_error(output, "command failed")?;
                        return Ok(false);
                    }
                }
                return Ok(!had_error);
            }
            Drain::InvalidInput => return Ok(false),
        }
    }
}

fn run_capture(
    mut input: impl Read,
    source: &str,
    session: &mut Session,
    config: SessionConfig,
    output: &mut impl Write,
) -> io::Result<bool> {
    let mut bytes = Vec::new();
    input.read_to_end(&mut bytes)?;
    let mut reader = FormReader::new(source);
    let feed_result = reader.feed(&bytes);
    let mut capture = Capture::new(bytes, session.bool_sort());
    if let Err(error) = feed_result {
        capture.reader_gap("reader-feed", &error);
    } else {
        reader.finish();
        let mut had_error = false;
        let mut state = ProtocolState::new(None);
        let mut sink = io::sink();
        match drain(
            &mut reader,
            session,
            config,
            &mut sink,
            &mut had_error,
            &mut state,
            Some(&mut capture),
        )? {
            Drain::Eof | Drain::Exit => {}
            Drain::NeedMore => capture.gap("reader-state", "finished input needs more bytes"),
            Drain::InvalidInput => {}
        }
        if had_error && capture.complete() {
            capture.gap("command-error", "a command failed");
        }
    }
    capture.require_check();
    let complete = capture.complete();
    output.write_all(capture.finish().as_bytes())?;
    output.flush()?;
    Ok(complete)
}

fn run_input(
    options: &Arguments,
    session: &mut Session,
    output: &mut impl Write,
) -> io::Result<bool> {
    let state = ProtocolState::for_input(options);
    #[cfg(feature = "certify")]
    unsat_core_track::begin(
        options.track,
        options.capture_cli,
        options.process_started,
        options.competition_time_limit,
    );
    if let Some(path) = &options.path {
        match File::open(path) {
            Ok(file) => {
                if options.capture_cli {
                    run_capture(
                        file,
                        &path.to_string_lossy(),
                        session,
                        options.config,
                        output,
                    )
                } else {
                    run_stream(
                        file,
                        &path.to_string_lossy(),
                        session,
                        options.config,
                        output,
                        state,
                    )
                }
            }
            Err(error) => Err(error),
        }
    } else {
        if options.capture_cli {
            run_capture(
                io::stdin().lock(),
                "<stdin>",
                session,
                options.config,
                output,
            )
        } else {
            run_stream(
                io::stdin().lock(),
                "<stdin>",
                session,
                options.config,
                output,
                state,
            )
        }
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn configure_single_worker_allocator(options: &Arguments) {
    let single_worker = match options.track {
        None
        | Some(
            CompetitionTrack::SingleQuery
            | CompetitionTrack::Incremental
            | CompetitionTrack::ModelValidation
            | CompetitionTrack::UnsatCore
            | CompetitionTrack::Parallel,
        ) => !options.capture_cli,
    };
    if !single_worker
        || env::var_os("MALLOC_ARENA_MAX").is_some()
        || env::var_os("GLIBC_TUNABLES").is_some()
    {
        return;
    }

    use std::os::raw::c_int;
    extern "C" {
        fn mallopt(parameter: c_int, value: c_int) -> c_int;
    }
    const M_ARENA_MAX: c_int = -8;
    const SINGLE_WORKER_ARENAS: c_int = 1;
    // glibc's arena limit must be set before the first thread starts.
    unsafe {
        mallopt(M_ARENA_MAX, SINGLE_WORKER_ARENAS);
    }
}

fn startup_arguments() -> Result<Arguments, ExitCode> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() == 1 {
        if args[0] == "--help" || args[0] == "-h" {
            print!("{}", usage());
            return Err(ExitCode::SUCCESS);
        }
        if args[0] == "--version" || args[0] == "-V" {
            println!("axiom-smt {}", env!("CARGO_PKG_VERSION"));
            return Err(ExitCode::SUCCESS);
        }
    }
    let competition_requested = args
        .iter()
        .any(|arg| arg == "--competition" || arg.to_string_lossy().starts_with("--competition="));
    if competition_requested {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let options = match arguments(args) {
        Ok(options) => options,
        Err(message) => {
            diagnostic(&message, competition_requested);
            return Err(ExitCode::FAILURE);
        }
    };
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    configure_single_worker_allocator(&options);
    Ok(options)
}

fn main() -> ExitCode {
    #[allow(clippy::disallowed_methods, reason = "R B287")]
    let process_started = Instant::now();
    let mut options = match startup_arguments() {
        Ok(options) => options,
        Err(status) => return status,
    };
    options.process_started = process_started;
    let stack_size = match solver_stack_size() {
        Ok(size) => size,
        Err(error) => {
            diagnostic(
                &format!("cannot read stack limit: {error}"),
                options.competition,
            );
            return ExitCode::FAILURE;
        }
    };
    start_solver(
        options,
        stack_size,
        axiom_smt::__runtime::MemoryGovernor::competition_on_main_thread,
    )
}

fn start_solver(
    options: Arguments,
    stack_size: usize,
    governor: impl FnOnce(
        usize,
        axiom_smt::__runtime::CompetitionMemoryBudget,
    ) -> io::Result<axiom_smt::__runtime::MemoryGovernor>,
) -> ExitCode {
    let competition = options.competition;
    let governor = if competition && !options.capture_cli {
        let budget = if options.track == Some(CompetitionTrack::Parallel) {
            axiom_smt::__runtime::CompetitionMemoryBudget::Parallel
        } else {
            axiom_smt::__runtime::CompetitionMemoryBudget::Ordinary
        };
        match governor(stack_size, budget) {
            Ok(governor) => Some(governor),
            Err(_) => return ExitCode::FAILURE,
        }
    } else {
        None
    };
    let resources = governor.as_ref().map(|governor| governor.resources());
    match std::thread::Builder::new()
        .name("smt-solver".into())
        .stack_size(stack_size)
        .spawn(move || -> ExitCode {
            let status = run_solver(options, resources);
            std::process::exit(i32::from(status != ExitCode::SUCCESS));
        }) {
        Ok(worker) => finish_solver(worker, governor),
        Err(error) => {
            diagnostic(&format!("cannot start solver worker: {error}"), competition);
            ExitCode::FAILURE
        }
    }
}

fn finish_solver(
    worker: std::thread::JoinHandle<ExitCode>,
    governor: Option<axiom_smt::__runtime::MemoryGovernor>,
) -> ExitCode {
    let result = if let Some(governor) = governor {
        governor.monitor_worker(worker)
    } else {
        worker.join()
    };
    match result {
        Ok(status) => status,
        Err(payload) => {
            std::mem::forget(payload);
            ExitCode::from(UNCAUGHT_PANIC_STATUS)
        }
    }
}

fn run_solver(
    options: Arguments,
    resources: Option<axiom_smt::__runtime::RuntimeResources>,
) -> ExitCode {
    let session = if let Some(resources) = resources {
        Session::try_with_runtime(options.config, resources)
    } else {
        Session::try_with_config(options.config)
    };
    // Process exit reclaims the session; its destructor would cost time proportional to the input.
    let mut session = match session {
        Ok(session) => ManuallyDrop::new(session),
        Err(error) => {
            diagnostic(
                &format!("invalid startup configuration: {error:?}"),
                options.competition,
            );
            return ExitCode::FAILURE;
        }
    };
    if let Some(path) = &options.search_trace {
        if let Err(error) = search_trace::start(path, options.search_trace_conflicts) {
            diagnostic(
                &format!("cannot create search trace: {error}"),
                options.competition,
            );
            return ExitCode::FAILURE;
        }
    }
    let stdout = io::stdout();
    let mut output = stdout.lock();
    let result = if options.competition {
        run_input(
            &options,
            &mut session,
            &mut CompetitionOutput::new(&mut output),
        )
    } else {
        run_input(&options, &mut session, &mut output)
    };
    if options.search_trace.is_some() {
        search_trace::finish();
    }
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            diagnostic(&format!("I/O error: {error}"), options.competition);
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
#[path = "../tests/support/proof_depth.rs"]
mod deep_pipeline;

#[cfg(test)]
#[path = "../tests/support/incremental_budget.rs"]
mod incremental_budget_tests;

#[cfg(test)]
#[path = "../tests/support/incremental_array_models.rs"]
mod incremental_array_model_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_smt::query::CancellationToken;
    use axiom_smt::reader::{SExprReader, Syntax};
    use axiom_smt::term::Operator;

    fn deep_stream(
        script: &str,
        session: &mut Session,
        config: SessionConfig,
        competition: bool,
    ) -> Vec<u8> {
        let mut output = Vec::new();
        let state = ProtocolState {
            stop_on_error: competition,
            ..ProtocolState::new(None)
        };
        let result = if competition {
            run_stream(
                script.as_bytes(),
                "deep.smt2",
                session,
                config,
                &mut CompetitionOutput::new(&mut output),
                state,
            )
        } else {
            run_stream(
                script.as_bytes(),
                "deep.smt2",
                session,
                config,
                &mut output,
                state,
            )
        };
        assert!(result.unwrap(), "{}", String::from_utf8_lossy(&output));
        output
    }

    #[test]
    fn depth_50000_pipeline_on_eight_mib_stack() {
        std::thread::Builder::new()
            .stack_size(deep_pipeline::TEST_STACK_BYTES)
            .spawn(|| {
                let configs = [
                    SessionConfig::default(),
                    #[cfg(feature = "proofs")]
                    SessionConfig {
                        proof_mode: ProofMode::Enabled,
                        ..SessionConfig::default()
                    },
                ];
                for config in configs {
                    for competition in [false, true] {
                        let script = deep_pipeline::sat_script();
                        let mut session = Session::try_with_config(config).unwrap();
                        let output = deep_stream(&script, &mut session, config, competition);
                        deep_pipeline::assert_sat_output(&output);
                        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
                        drop(session);

                        let script = deep_pipeline::unsat_script();
                        let mut session = Session::try_with_config(config).unwrap();
                        let output = deep_stream(&script, &mut session, config, competition);
                        assert_eq!(output, b"unsat\n");
                        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
                        #[cfg(feature = "proofs")]
                        if config.proof_mode == ProofMode::Enabled {
                            let mut proof = Vec::new();
                            session.write_current_unsat_proof(&mut proof).unwrap();
                            let proof = std::str::from_utf8(&proof).unwrap();
                            assert!(proof.contains("(assume "));
                            assert!(proof
                                .lines()
                                .last()
                                .unwrap()
                                .contains("(cl) :rule resolution"));
                        }
                        drop(session);
                    }
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn depth_50000_capture_and_rejection_on_eight_mib_stack() {
        std::thread::Builder::new()
            .stack_size(deep_pipeline::TEST_STACK_BYTES)
            .spawn(|| {
                let mut session = Session::new();
                let script = deep_pipeline::unsat_script();
                let mut output = Vec::new();
                assert!(run_capture(
                    script.as_bytes(),
                    "deep-capture.smt2",
                    &mut session,
                    SessionConfig::default(),
                    &mut output,
                )
                .unwrap());
                assert!(std::str::from_utf8(&output)
                    .unwrap()
                    .ends_with("end\tcomplete\t1\n"));
                assert_eq!(session.check_status(), None);
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Unsat)
                );

                let before = session.query_generation();
                let invalid = format!(
                    "(assert {}unknown{})",
                    "(not ".repeat(deep_pipeline::DEPTH),
                    ")".repeat(deep_pipeline::DEPTH)
                );
                output.clear();
                assert!(!run_stream(
                    invalid.as_bytes(),
                    "deep-invalid.smt2",
                    &mut session,
                    SessionConfig::default(),
                    &mut output,
                    ProtocolState::new(None),
                )
                .unwrap());
                assert!(std::str::from_utf8(&output).unwrap().starts_with("(error "));
                assert_eq!(session.query_generation(), before);
                assert_eq!(session.check_status(), Some(CheckStatus::Unsat));

                let malformed = format!("(assert {}p", "(not ".repeat(deep_pipeline::DEPTH));
                output.clear();
                assert!(!run_stream(
                    malformed.as_bytes(),
                    "deep-malformed.smt2",
                    &mut session,
                    SessionConfig::default(),
                    &mut output,
                    ProtocolState::new(None),
                )
                .unwrap());
                assert!(std::str::from_utf8(&output).unwrap().starts_with("(error "));
                assert_eq!(session.query_generation(), before);
                assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn unsat_core_track_value_is_admitted_only_with_its_feature() {
        let track =
            arguments([OsString::from("--competition=unsat-core")]).map(|options| options.track);
        if cfg!(feature = "certify") {
            assert_eq!(track, Ok(Some(CompetitionTrack::UnsatCore)));
        } else {
            assert_eq!(track, Err(String::from("invalid competition track")));
        }
    }

    #[test]
    fn competition_runtime_startup_fails_before_input_in_subprocess() {
        if std::env::var_os("AXIOM_RUNTIME_STARTUP_CHILD").is_some() {
            std::panic::set_hook(Box::new(|_| {}));
            let input = std::env::var_os("AXIOM_RUNTIME_STARTUP_INPUT").unwrap();
            let unavailable_proc =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("target/no-such-proc-accounting");
            let flag = std::env::var_os("AXIOM_RUNTIME_STARTUP_FLAG").unwrap();
            let options = arguments([flag, input]).unwrap();
            let code = start_solver(options, SOLVER_STACK_BYTES, |stack_size, budget| {
                axiom_smt::__runtime::MemoryGovernor::from_proc_on_main_thread(
                    &unavailable_proc,
                    stack_size,
                    budget,
                )
            });
            std::process::exit(if code == ExitCode::FAILURE { 1 } else { 0 });
        }
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("target")
            .join(format!("memory-startup-{}.smt2", std::process::id()));
        std::fs::write(&path, b"(check-sat)").unwrap();
        for flag in [
            "--competition",
            "--competition=single-query",
            "--competition=incremental",
            "--competition=model-validation",
            "--competition=parallel",
        ] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "tests::competition_runtime_startup_fails_before_input_in_subprocess",
                    "--nocapture",
                ])
                .env("AXIOM_RUNTIME_STARTUP_CHILD", "1")
                .env("AXIOM_RUNTIME_STARTUP_INPUT", &path)
                .env("AXIOM_RUNTIME_STARTUP_FLAG", flag)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(1), "{flag}: {output:?}");
            assert!(output.stderr.is_empty(), "{flag}: {output:?}");
            assert_eq!(output.stdout, b"\nrunning 1 test\n", "{flag}: {output:?}");
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn competition_monitor_worker_panic_is_silent_and_exit_mid_sample_does_not_wait() {
        use axiom_smt::__runtime::{AccountingScope, MemoryGovernor};
        use std::sync::mpsc;
        if let Some(mode) = std::env::var_os("AXIOM_MONITOR_CHILD") {
            std::panic::set_hook(Box::new(|_| {}));
            let (entered, observing) = mpsc::channel();
            let (_release, blocked) = mpsc::channel::<()>();
            let governor = MemoryGovernor::with_main_thread_pressure_reader(
                AccountingScope::ProcessOnly,
                move || {
                    entered.send(()).unwrap();
                    if mode == "exit" {
                        let _ = blocked.recv();
                    }
                    Ok(false)
                },
            );
            let worker = std::thread::spawn(move || {
                observing.recv_timeout(Duration::from_secs(5)).unwrap();
                if std::env::var_os("AXIOM_MONITOR_CHILD").unwrap() == "exit" {
                    std::process::exit(23);
                }
                panic!("solver worker panic");
            });
            let status = finish_solver(worker, Some(governor));
            let code = if status == ExitCode::from(UNCAUGHT_PANIC_STATUS) {
                i32::from(UNCAUGHT_PANIC_STATUS)
            } else {
                i32::from(status != ExitCode::SUCCESS)
            };
            std::process::exit(code);
        }
        for (mode, expected) in [("panic", 101), ("exit", 23)] {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "tests::competition_monitor_worker_panic_is_silent_and_exit_mid_sample_does_not_wait", "--nocapture"])
                .env("AXIOM_MONITOR_CHILD", mode)
                .output().unwrap();
            assert_eq!(output.status.code(), Some(expected), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, b"\nrunning 1 test\n");
        }
    }

    #[test]
    fn competition_memory_poll_publishes_memout_without_artifact() {
        competition_memory_transcript(
            "competition_memory_poll_publishes_memout_without_artifact",
            "--competition",
            "(assert false)(check-sat)(get-info :reason-unknown)(get-model)(check-sat)",
            "unknown\n(:reason-unknown memout)\n(error \"command failed\")\n",
            1,
        );
    }

    #[test]
    fn competition_single_query_memout_obeys_profile() {
        competition_track_memory_transcripts(
            "competition_single_query_memout_obeys_profile",
            "--competition=single-query",
            "(set-option :print-success false)(set-logic QF_UF)(assert false)(check-sat)",
            "(set-info :status unknown)(exit)",
            "unknown\n",
            0,
        );
    }

    #[test]
    fn competition_parallel_memout_obeys_profile() {
        competition_track_memory_transcripts(
            "competition_parallel_memout_obeys_profile",
            "--competition=parallel",
            "(set-option :print-success false)(set-logic QF_UF)(assert false)(check-sat)",
            "(set-info :status unknown)(exit)",
            "unknown\n",
            0,
        );
    }

    #[test]
    fn competition_incremental_memout_obeys_profile() {
        competition_track_memory_transcripts(
            "competition_incremental_memout_obeys_profile",
            "--competition=incremental",
            "(set-option :print-success true)(set-logic QF_UF)(assert false)(check-sat)",
            "(push 1)(pop 1)(check-sat)(exit)",
            "success\nsuccess\nsuccess\nunknown\nsuccess\nsuccess\nunknown\n",
            1,
        );
    }

    #[test]
    fn competition_model_validation_memout_obeys_profile() {
        competition_track_memory_transcripts(
            "competition_model_validation_memout_obeys_profile",
            "--competition=model-validation",
            "(set-option :print-success false)(set-option :produce-models true)\
             (set-logic QF_UF)(assert false)(check-sat)",
            "(get-model)(check-sat)(exit)",
            "unknown\n(error \"command failed\")\n",
            1,
        );
    }

    fn competition_track_memory_transcripts(
        test: &str,
        flag: &str,
        prefix: &str,
        suffix: &str,
        expected: &str,
        exit_code: i32,
    ) {
        competition_memory_transcript(
            test,
            flag,
            &format!("{prefix}{suffix}"),
            expected,
            exit_code,
        );
        let acknowledgments = if flag == "--competition=incremental" {
            "success\nsuccess\nsuccess\n"
        } else {
            ""
        };
        competition_memory_transcript(
            test,
            flag,
            &format!("{prefix}(get-info :reason-unknown)(check-sat)(exit)"),
            &format!("{acknowledgments}unknown\n(error \"command failed\")\n"),
            1,
        );
    }

    fn competition_memory_transcript(
        test: &str,
        flag: &str,
        script: &str,
        expected: &str,
        exit_code: i32,
    ) {
        use axiom_smt::__runtime::{AccountingScope, MemoryGovernor};
        if let Some(input) = std::env::var_os("AXIOM_RUNTIME_MEMORY_CHILD") {
            std::panic::set_hook(Box::new(|_| {}));
            let marker = std::env::var_os("AXIOM_RUNTIME_MEMORY_MARKER");
            let mut args = vec![flag.into(), "--stats".into()];
            if marker.is_none() {
                args.push(input);
            }
            if let Some(proof) = std::env::var_os("AXIOM_RUNTIME_MEMORY_PROOF") {
                args.push("--proofs".into());
                if flag != "--competition=incremental" {
                    args.push(format!("--proof-output={}", Path::new(&proof).display()).into());
                }
            }
            let code = start_solver(arguments(args).unwrap(), SOLVER_STACK_BYTES, |_, budget| {
                assert_eq!(
                    budget,
                    if flag == "--competition=parallel" {
                        axiom_smt::__runtime::CompetitionMemoryBudget::Parallel
                    } else {
                        axiom_smt::__runtime::CompetitionMemoryBudget::Ordinary
                    }
                );
                if let Some(marker) = marker {
                    let governor = MemoryGovernor::with_main_thread_pressure_reader(
                        AccountingScope::ProcessOnly,
                        || Ok(true),
                    );
                    let resources = governor.resources();
                    std::thread::spawn(move || {
                        let deadline = std::time::Instant::now() + Duration::from_secs(5);
                        while !resources.memory_pressure() {
                            assert!(std::time::Instant::now() < deadline);
                            std::thread::sleep(Duration::from_millis(1));
                        }
                        std::fs::write(marker, []).unwrap();
                    });
                    Ok(governor)
                } else {
                    MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true))
                }
            });
            std::process::exit(if code == ExitCode::FAILURE { 1 } else { 0 });
        }
        let stem = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("target")
            .join(format!("memory-stop-{test}-{}", std::process::id()));
        let input = stem.with_extension("smt2");
        let proof = stem.with_extension("alethe");
        std::fs::write(&input, script).unwrap();
        for main_thread in [false, true] {
            for proofs in [false, true] {
                if proofs && !cfg!(feature = "proofs") {
                    continue;
                }
                std::fs::write(&proof, []).unwrap();
                let mut child = std::process::Command::new(std::env::current_exe().unwrap());
                child
                    .args(["--exact", &format!("tests::{test}"), "--nocapture"])
                    .env("AXIOM_RUNTIME_MEMORY_CHILD", &input);
                if proofs {
                    child.env("AXIOM_RUNTIME_MEMORY_PROOF", &proof);
                }
                child
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::piped());
                let output = if main_thread {
                    let marker = stem.with_extension("sampled");
                    child
                        .env("AXIOM_RUNTIME_MEMORY_MARKER", &marker)
                        .stdin(std::process::Stdio::piped());
                    let mut child = child.spawn().unwrap();
                    let deadline = std::time::Instant::now() + Duration::from_secs(5);
                    while !marker.exists() {
                        if std::time::Instant::now() >= deadline {
                            child.kill().unwrap();
                            panic!(
                                "main thread failed to sample: {:?}",
                                child.wait_with_output().unwrap()
                            );
                        }
                        std::thread::sleep(Duration::from_millis(1));
                    }
                    child
                        .stdin
                        .take()
                        .unwrap()
                        .write_all(&std::fs::read(&input).unwrap())
                        .unwrap();
                    let output = child.wait_with_output().unwrap();
                    std::fs::remove_file(marker).unwrap();
                    output
                } else {
                    child.output().unwrap()
                };
                assert_eq!(output.status.code(), Some(exit_code), "{flag}: {output:?}");
                assert!(output.stderr.is_empty(), "{flag}: {output:?}");
                assert_eq!(
                    output.stdout,
                    format!("\nrunning 1 test\n{expected}").as_bytes(),
                    "{flag}, main_thread={main_thread}, proofs={proofs}: {output:?}"
                );
                assert!(std::fs::read(&proof).unwrap().is_empty());
            }
        }
        std::fs::remove_file(input).unwrap();
        std::fs::remove_file(proof).unwrap();
    }

    #[test]
    fn competition_failed_memory_recapture_stops_after_reasoned_unknown() {
        use axiom_smt::__runtime::{AccountingScope, MemoryGovernor};
        let governor =
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true))
                .unwrap();
        let mut session =
            Session::try_with_runtime(SessionConfig::default(), governor.resources()).unwrap();
        let mut output = Vec::new();
        let result = run_stream(
            b"(check-sat)(get-info :reason-unknown)(check-sat)(reset)(check-sat)".as_slice(),
            "memory.smt2",
            &mut session,
            SessionConfig::default(),
            &mut CompetitionOutput::new(&mut output),
            ProtocolState {
                stop_on_error: true,
                ..ProtocolState::new(None)
            },
        );
        assert!(result.is_err());
        assert_eq!(output, b"unknown\n(:reason-unknown memout)\nunknown\n");
        assert!(session.competition_memory_rebuild_failed());
    }

    #[test]
    fn competition_memory_pressure_stops_a_routed_check() {
        use axiom_smt::__runtime::{AccountingScope, MemoryGovernor};
        let governor =
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true))
                .unwrap();
        let mut session =
            Session::try_with_runtime(SessionConfig::default(), governor.resources()).unwrap();
        let mut output = Vec::new();
        let result = run_stream(
            b"(set-logic QF_LIA)(declare-const x Int)(assert (>= x 0))(check-sat)(get-info :reason-unknown)"
                .as_slice(),
            "memory.smt2",
            &mut session,
            SessionConfig::default(),
            &mut CompetitionOutput::new(&mut output),
            ProtocolState::new(None),
        );
        assert!(result.is_ok(), "{result:?}");
        assert_eq!(output, b"unknown\n(:reason-unknown memout)\n");
    }

    #[test]
    fn competition_bit_vector_assertion_stopped_by_memory_answers_unknown_not_an_error() {
        use axiom_smt::__runtime::{AccountingScope, MemoryGovernor};
        let governor =
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true))
                .unwrap();
        let mut session =
            Session::try_with_runtime(SessionConfig::default(), governor.resources()).unwrap();
        let mut output = Vec::new();
        let result = run_stream(
            b"(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= x x))(check-sat)\
              (get-info :reason-unknown)"
                .as_slice(),
            "memory.smt2",
            &mut session,
            SessionConfig::default(),
            &mut CompetitionOutput::new(&mut output),
            ProtocolState {
                stop_on_error: true,
                ..ProtocolState::new(None)
            },
        );
        assert_eq!(
            String::from_utf8(output).unwrap(),
            "unknown\n(:reason-unknown memout)\n",
            "{result:?}"
        );
        assert_eq!(session.assertions().count(), 0);
    }

    #[test]
    fn cli_array_internal_fault_is_flushed_unknown_with_internal_reason_and_failure_status() {
        #[derive(Default)]
        struct Output {
            bytes: Vec<u8>,
            flushes: usize,
        }
        impl Write for Output {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.bytes.extend_from_slice(bytes);
                Ok(bytes.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                self.flushes += 1;
                Ok(())
            }
        }
        let status = CheckStatus::Unknown(UnknownReason::InternalFault(
            axiom_smt::session::CheckPhase::OriginalEvaluation,
        ));
        let mut output = Output::default();
        let mut had_error = false;
        check_response(&mut output, Ok(status), &mut had_error).unwrap();
        assert!(had_error);
        assert_eq!(output.bytes, b"unknown\n");
        assert_eq!(output.flushes, 1);
        assert!(reason_unknown_response(&mut output, Some(status)).unwrap());
        assert_eq!(output.bytes, b"unknown\n(:reason-unknown internal-error)\n");
        assert_eq!(output.flushes, 2);
    }

    #[test]
    fn cli_array_internal_fault_stops_competition_before_the_next_form() {
        let mut output = Vec::new();
        let mut had_error = false;
        check_response(
            &mut output,
            Ok(CheckStatus::Unknown(UnknownReason::InternalFault(
                axiom_smt::session::CheckPhase::OriginalEvaluation,
            ))),
            &mut had_error,
        )
        .unwrap();
        let mut reader = FormReader::new("fault.smt2");
        reader.feed(b"(reset)(check-sat)").unwrap();
        reader.finish();
        let mut session = Session::new();
        let generation = session.query_generation();
        let mut state = ProtocolState::new(None);
        state.stop_on_error = true;
        assert!(matches!(
            drain(
                &mut reader,
                &mut session,
                SessionConfig::default(),
                &mut output,
                &mut had_error,
                &mut state,
                None,
            )
            .unwrap(),
            Drain::InvalidInput
        ));
        assert_eq!(session.query_generation(), generation);
        assert_eq!(output, b"unknown\n");
    }

    #[test]
    fn cli_unknown_causes_and_internal_errors_have_distinct_responses() {
        use axiom_smt::check_control::ResourceKind;
        use axiom_smt::session::CheckPhase;
        for (reason, spelling) in [
            (
                UnknownReason::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory)),
                "memout",
            ),
            (UnknownReason::CertificateRejected, "certificate-rejected"),
            (UnknownReason::IncompleteReasoning, "incomplete"),
            (UnknownReason::Stopped(StopReason::Cancelled), "cancelled"),
            (UnknownReason::Stopped(StopReason::TimedOut), "timeout"),
            (
                UnknownReason::Stopped(StopReason::ResourceExhausted(
                    ResourceKind::IdentityCapacity,
                )),
                "resourceout",
            ),
        ] {
            let mut output = Vec::new();
            let status = CheckStatus::Unknown(reason);
            let mut had_error = false;
            check_response(&mut output, Ok(status), &mut had_error).unwrap();
            assert!(!had_error);
            assert!(reason_unknown_response(&mut output, Some(status)).unwrap());
            assert_eq!(
                String::from_utf8(output).unwrap(),
                format!("unknown\n(:reason-unknown {spelling})\n")
            );
        }
        for (error, text) in [
            (
                CheckError::Internal(CheckPhase::Model),
                "internal solver error: Model",
            ),
            (
                CheckError::Internal(CheckPhase::OriginalEvaluation),
                "internal solver error: OriginalEvaluation",
            ),
            (
                CheckError::Unusable(CheckPhase::Model),
                "session unusable; use (reset)",
            ),
        ] {
            let mut output = Vec::new();
            let mut had_error = false;
            check_response(&mut output, Err(error), &mut had_error).unwrap();
            assert!(had_error);
            assert_eq!(
                String::from_utf8(output.clone()).unwrap(),
                format!("(error \"{text}\")\n")
            );
            assert!(!reason_unknown_response(&mut output, None).unwrap());
            assert!(!String::from_utf8(output)
                .unwrap()
                .lines()
                .any(|line| matches!(line, "sat" | "unsat" | "unknown")));
        }
    }

    #[test]
    fn cli_capture_fault_is_an_internal_check_error_without_status() {
        use axiom_smt::reader::SourceSpan;
        use axiom_smt::term::TermError;
        let span = SourceSpan {
            source: "fault.smt2".into(),
            start: 0,
            end: 11,
        };
        let error = CommandError {
            source: Box::new(span.clone()),
            span,
            command: Some("check-sat".into()),
            kind: CommandErrorKind::Session(SessionError::InternalCapture(Box::new(
                TermError::ForeignContext,
            ))),
        };
        let mut output = Vec::new();
        command_error(&mut output, &error).unwrap();
        assert_eq!(
            String::from_utf8(output).unwrap(),
            "(error \"internal solver error: Capture\")\n"
        );
    }

    #[test]
    fn cli_model_error_has_no_model_prefix_and_later_valid_request_uses_current_sat() {
        let mut session = Session::new();
        session.declare("unused", &[], session.bool_sort()).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()),
            Ok(CheckStatus::Sat)
        );
        let handle = session.current_model_handle().unwrap();
        let mut output = Vec::new();
        assert!(!model_response(&mut output, Err(ModelAccessError::Internal)).unwrap());
        assert_eq!(
            String::from_utf8(output.clone()).unwrap(),
            "(error \"model access error: Internal\")\n"
        );
        assert_eq!(session.current_model_handle(), Some(handle));
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        output.clear();
        let model = session.serialize_model(handle).unwrap();
        assert!(model_response(&mut output, session.serialize_model(handle)).unwrap());
        assert_eq!(String::from_utf8(output).unwrap(), format!("{model}\n"));
        assert_eq!(model.matches("(define-fun |unused| ").count(), 1);
        assert_eq!(session.current_model_handle(), Some(handle));
    }

    #[test]
    fn deep_render_and_native_capture_are_stack_safe() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let depth = 5_000;
                let source = format!("{}true{}", "(not ".repeat(depth), ")".repeat(depth));
                let mut reader = SExprReader::new("render.smt2");
                reader.feed(source.as_bytes()).unwrap();
                reader.finish();
                let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                    panic!("expected form")
                };
                assert_eq!(render_expr(&form), source);

                let script = b"(assert true)(check-sat)";
                let mut reader = SExprReader::new("capture.smt2");
                reader.feed(script).unwrap();
                reader.finish();
                let ReadOutcome::Item(assert_form) = reader.next_form().unwrap() else {
                    panic!("expected assert form")
                };
                let ReadOutcome::Item(check_form) = reader.next_form().unwrap() else {
                    panic!("expected check form")
                };
                let mut session = Session::new();
                let mut term = session.bool_const(true).unwrap();
                for _ in 0..depth {
                    term = session.construct(Operator::Not, &[term]).unwrap();
                }
                let before = session.query_generation();
                let assertion = session.assert(term, None).unwrap();
                let mut capture = Capture::new(script.to_vec(), session.bool_sort());
                capture
                    .accepted(
                        &Syntax::from_tree(&assert_form).root(),
                        before,
                        &session,
                        Some(AppliedCommand::Assert(assertion)),
                        "",
                    )
                    .unwrap();
                let before = session.query_generation();
                let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                capture
                    .check(&Syntax::from_tree(&check_form).root(), before, &snapshot)
                    .unwrap();
                let record = capture.finish();
                assert!(record.ends_with("end\tcomplete\t1\n"));
                assert_eq!(record.matches("qterm\t0\t").count(), depth + 1);
                assert!(record.contains("qterm\t0\t5000\tnot\t0\t4999"));
                assert!(session.current_model_handle().is_none());

                let cancellation = CancellationToken::new();
                cancellation.cancel();
                let before = session.query_generation();
                let stopped = session
                    .prepare_controlled_query(
                        &[],
                        CheckLimits {
                            cancellation: Some(cancellation),
                            ..CheckLimits::default()
                        },
                    )
                    .unwrap();
                let mut stopped_capture = Capture::new(script.to_vec(), session.bool_sort());
                observe_prepared(
                    &mut stopped_capture,
                    &Syntax::from_tree(&check_form).root(),
                    before,
                    &session,
                    &stopped,
                );
                let stopped_record = stopped_capture.finish();
                assert!(stopped_record.contains("\tstopped\t"));
                assert!(stopped_record.ends_with("end\tincomplete\t0\n"));
                assert!(!stopped_record
                    .lines()
                    .any(|line| ["sat", "unsat", "unknown"].contains(&line)));
                assert_eq!(session.check_status(), None);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn deep_capture_rejection_and_reader_failure_are_stack_safe() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let depth = 5_000;
                let assertion = format!("(assert {}true{})", "(".repeat(depth), ")".repeat(depth));
                let mut session = Session::new();
                let before = session.query_generation();
                let mut output = Vec::new();
                assert!(!run_capture(
                    assertion.as_bytes(),
                    "deep.smt2",
                    &mut session,
                    SessionConfig::default(),
                    &mut output,
                )
                .unwrap());
                let record = String::from_utf8(output).unwrap();
                assert!(record.contains("\trejected\t"));
                assert!(record.ends_with("end\tincomplete\t0\n"));
                assert_eq!(session.query_generation(), before);

                let malformed = format!("{}true", "(".repeat(depth));
                let mut output = Vec::new();
                assert!(!run_capture(
                    malformed.as_bytes(),
                    "malformed.smt2",
                    &mut session,
                    SessionConfig::default(),
                    &mut output,
                )
                .unwrap());
                assert!(String::from_utf8(output)
                    .unwrap()
                    .ends_with("end\tincomplete\t0\n"));
                assert_eq!(session.query_generation(), before);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn capture_only_does_not_commit_a_check_result() {
        let script = b"(declare-const p Bool)(assert p)(check-sat)";
        let mut session = Session::new();
        let mut output = Vec::new();
        assert!(run_capture(
            &script[..],
            "test.smt2",
            &mut session,
            SessionConfig::default(),
            &mut output
        )
        .unwrap());
        assert_eq!(session.check_status(), None);
        assert!(String::from_utf8(output)
            .unwrap()
            .contains("end\tcomplete\t1"));

        let mut normal_session = Session::new();
        let mut normal_output = Vec::new();
        assert!(run_stream(
            &script[..],
            "test.smt2",
            &mut normal_session,
            SessionConfig::default(),
            &mut normal_output,
            ProtocolState::new(None),
        )
        .unwrap());
        assert_eq!(normal_session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(normal_output, b"sat\n");
    }

    #[test]
    fn stopped_admission_has_no_snapshot_or_result() {
        let script = b"(check-sat)";
        let mut reader = SExprReader::new("test.smt2");
        reader.feed(script).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("missing check form");
        };
        let mut session = Session::new();
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let before = session.query_generation();
        let prepared = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    timeout: None,
                    cancellation: Some(cancellation),
                },
            )
            .unwrap();
        assert!(prepared.snapshot().is_none());
        let mut capture = Capture::new(script.to_vec(), session.bool_sort());
        observe_prepared(
            &mut capture,
            &Syntax::from_tree(&form).root(),
            before,
            &session,
            &prepared,
        );
        let record = capture.finish();
        assert!(record.contains("\tstopped\t"));
        assert!(record.ends_with("end\tincomplete\t0\n"));
        assert_eq!(session.check_status(), None);
    }

    #[test]
    fn rejected_sort_mismatch_is_stable_across_session_owners() {
        let script = b"(declare-sort U 0)(declare-const a U)(assert (= a true))(check-sat)";
        let mut first_session = Session::new();
        let mut first = Vec::new();
        assert!(!run_capture(
            &script[..],
            "first.smt2",
            &mut first_session,
            SessionConfig::default(),
            &mut first
        )
        .unwrap());
        let mut second_session = Session::new();
        let mut second = Vec::new();
        assert!(!run_capture(
            &script[..],
            "second.smt2",
            &mut second_session,
            SessionConfig::default(),
            &mut second
        )
        .unwrap());
        assert_eq!(first, second);
        let record = String::from_utf8(first).unwrap();
        let detail = record
            .lines()
            .find(|line| line.starts_with("event\t2\trejected\t"))
            .unwrap()
            .split('\t')
            .nth(7)
            .unwrap();
        let decoded = (0..detail.len())
            .step_by(2)
            .map(|index| u8::from_str_radix(&detail[index..index + 2], 16).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            String::from_utf8(decoded).unwrap(),
            "elaborate.session.term.sort-mismatch@45:55"
        );
    }

    fn run_driver_in_child(input: std::ffi::OsString) {
        let options = arguments([input]).unwrap();
        let code = start_solver(options, SOLVER_STACK_BYTES, |stack_size, budget| {
            axiom_smt::__runtime::MemoryGovernor::competition_on_main_thread(stack_size, budget)
        });
        std::process::exit(i32::from(code != ExitCode::SUCCESS));
    }

    fn spawn_child(test: &str, input: &std::path::Path) -> std::process::Output {
        std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("AXIOM_PARK_EXIT_CHILD", "1")
            .env("AXIOM_PARK_EXIT_INPUT", input)
            .env("AXIOM_PARK_DROP_PROBE", "1")
            .output()
            .unwrap()
    }

    #[test]
    fn sat_answer_and_model_unchanged() {
        if std::env::var_os("AXIOM_PARK_EXIT_CHILD").is_some() {
            run_driver_in_child(std::env::var_os("AXIOM_PARK_EXIT_INPUT").unwrap());
        }
        let path =
            std::env::temp_dir().join(format!("park-answer-sat-{}.smt2", std::process::id()));
        std::fs::write(
            &path,
            b"(set-option :produce-models true)(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (or p q))(assert (not (and p q)))(check-sat)(get-value (p q))\n",
        )
        .unwrap();
        let output = spawn_child("tests::sat_answer_and_model_unchanged", &path);
        std::fs::remove_file(path).unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(
            output.stdout.ends_with(b"sat\n((p true) (q false))\n"),
            "the sat answer and model must be printed unchanged: {output:?}"
        );
        assert!(
            !output.stderr.windows(12).any(|w| w == *b"park-dropped"),
            "parked remains must not free before the binary's process exit: {output:?}"
        );
    }

    #[test]
    fn unsat_answer_unchanged() {
        if std::env::var_os("AXIOM_PARK_EXIT_CHILD").is_some() {
            run_driver_in_child(std::env::var_os("AXIOM_PARK_EXIT_INPUT").unwrap());
        }
        let path =
            std::env::temp_dir().join(format!("park-answer-unsat-{}.smt2", std::process::id()));
        std::fs::write(
            &path,
            b"(set-logic QF_UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (not p))(assert (not q))(assert (or p q))(check-sat)\n",
        )
        .unwrap();
        let output = spawn_child("tests::unsat_answer_unchanged", &path);
        std::fs::remove_file(path).unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert!(
            output.stdout.ends_with(b"unsat\n"),
            "the unsat answer must be printed unchanged: {output:?}"
        );
        assert!(
            !output.stderr.windows(12).any(|w| w == *b"park-dropped"),
            "parked remains must not free before the binary's process exit: {output:?}"
        );
    }
}

// Named unsat cores ship in the certify build, whose checked solve re-solves every core before
// release; without it every hook is the statement it wraps, so `--competition=unsat-core` stays
// refused and the core option and command stay unsupported.
#[cfg(feature = "certify")]
mod unsat_core_track;

#[cfg(not(feature = "certify"))]
mod unsat_core_track {
    pub(crate) fn guarded() -> bool {
        false
    }

    pub(crate) fn prepare(
        _: &axiom_smt::session::Session,
        _: &crate::ProtocolState,
        status: axiom_smt::session::CheckStatus,
    ) -> axiom_smt::session::CheckStatus {
        status
    }

    pub(crate) fn route_cores(_: &crate::ProtocolState) -> Option<axiom_smt::query::CheckLimits> {
        None
    }

    pub(crate) fn prepare_route(
        _: &mut crate::ProtocolState,
        _: Option<axiom_smt::__runtime::RuntimeResources>,
    ) -> axiom_smt::session::CheckStatus {
        axiom_smt::session::CheckStatus::Unknown(
            axiom_smt::session::UnknownReason::IncompleteReasoning,
        )
    }

    macro_rules! serve_before {
        ($($hook:ident),*; $($statement:tt)*) => {
            $($statement)*
        };
    }
    pub(crate) use serve_before;

    macro_rules! capture_before {
        ($($hook:ident),*; $($statement:tt)*) => {
            $($statement)*
        };
    }
    pub(crate) use capture_before;

    macro_rules! admit {
        ($($hook:ident),*; $($statement:tt)*) => {
            $($statement)*
        };
    }
    pub(crate) use admit;

    macro_rules! record_before {
        ($form:ident, $applied:expr; $($statement:tt)*) => {
            $($statement)*
        };
    }
    pub(crate) use record_before;
}
