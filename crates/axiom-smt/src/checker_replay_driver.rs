use std::cell::Cell;
use std::io::{BufRead, BufReader, Write};
use std::time::Instant;

thread_local! {
    static NANOS: Cell<u128> = const { Cell::new(0) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

fn counter(command: &str) {
    let Some(path) = std::env::var_os("BV_CHECK_CONTROL") else {
        return;
    };
    let mut file = std::fs::OpenOptions::new().write(true).open(path).unwrap();
    writeln!(file, "{command}").unwrap();
    file.flush().unwrap();
    let ack = std::fs::File::open(std::env::var_os("BV_CHECK_ACK").unwrap()).unwrap();
    let mut reply = String::new();
    BufReader::new(ack).read_line(&mut reply).unwrap();
    assert_eq!(reply.trim(), "ack");
}

pub(crate) fn measure<T>(run: impl FnOnce() -> T) -> T {
    if std::env::var_os("BV_CHECK_MEASURE").is_none() {
        return run();
    }
    counter("enable");
    let started = Instant::now();
    let result = run();
    let elapsed = started.elapsed().as_nanos();
    counter("disable");
    NANOS.with(|value| value.set(value.get() + elapsed));
    CALLS.with(|value| value.set(value.get() + 1));
    result
}

pub(crate) fn report() {
    let nanos = NANOS.with(Cell::get);
    let calls = CALLS.with(Cell::get);
    println!("checker-region\t{calls}\t{nanos}");
}

#[derive(Debug, Default)]
struct CaptureSummary {
    routed_checks: usize,
    native_checks: usize,
    native_fallbacks: usize,
    native_core_replays: usize,
    routed_core_replays: usize,
    models: usize,
    values: usize,
    statuses: Vec<crate::session::CheckStatus>,
}

#[derive(Default)]
struct CaptureSource {
    forms: Vec<String>,
    levels: Vec<usize>,
    base: usize,
}

impl CaptureSource {
    fn accepted(
        &mut self,
        source: &str,
        command: Option<crate::command::AppliedCommand>,
        count: usize,
        control: &crate::check_control::CheckControl,
    ) -> Result<(), String> {
        use crate::command::AppliedCommand;
        match command {
            Some(AppliedCommand::Reset) => *self = Self::default(),
            Some(AppliedCommand::ResetAssertions) => {
                self.forms.truncate(self.base);
                self.levels.clear();
            }
            Some(AppliedCommand::Push) => {
                for _ in 0..count {
                    control.poll().map_err(|error| format!("{error:?}"))?;
                    self.levels.push(self.forms.len());
                }
            }
            Some(AppliedCommand::Pop) => {
                let kept = self.levels.len().saturating_sub(count);
                if let Some(&open) = self.levels.get(kept) {
                    self.forms.truncate(open);
                }
                self.levels.truncate(kept);
            }
            None => {
                self.forms.push(source.into());
                self.base = self.forms.len();
            }
            Some(_) => self.forms.push(source.into()),
        }
        Ok(())
    }
}

fn capture_script(input: &str, track: &str) -> Result<CaptureSummary, String> {
    use crate::check_control::CheckControl;
    use crate::command::{
        execute_node, execute_uf_node, AppliedCommand, CommandOutcomeKind, CommandRequest,
        OptionSetting, SourceRecords,
    };
    use crate::query::{CheckLimits, Logic, ProofMode, SessionConfig};
    use crate::reader::{FormReader, NodeKind, ReadOutcome};
    use crate::script_route::{self, Reply};
    #[cfg(feature = "certify")]
    use crate::session::{core_command, CoreCommand, UnknownReason};
    use crate::session::{CheckStatus, Session};

    let core_track = track == "UnsatCore";
    if core_track && !cfg!(feature = "certify") {
        return Err("native profile refuses UnsatCore without certify".into());
    }
    let limits = CheckLimits::default();
    let control = CheckControl::new(&limits);
    let config = SessionConfig::default();
    let mut reader = FormReader::new("certificate-capture");
    reader
        .feed(input.as_bytes())
        .map_err(|error| format!("{error:?}"))?;
    reader.finish();
    let mut session = Session::new();
    let mut route = None;
    let mut start_mode = true;
    let mut models = false;
    let mut source = CaptureSource::default();
    #[cfg(feature = "certify")]
    let mut current_query = None;
    #[cfg(feature = "certify")]
    let mut core_ready = false;
    let mut summary = CaptureSummary::default();
    loop {
        control.poll().map_err(|error| format!("{error:?}"))?;
        let form = match reader.next_form().map_err(|error| format!("{error:?}"))? {
            ReadOutcome::Item(form) => form,
            ReadOutcome::Eof => return Ok(summary),
            ReadOutcome::NeedMore => return Err("finished input needs more bytes".into()),
        };
        let span = form.span();
        let text = &input[span.start..span.end];
        let (head, count) = match form.kind() {
            NodeKind::List(items) => {
                let head = match items.first().map(|node| node.kind()) {
                    Some(NodeKind::Atom(token)) => token.text(),
                    _ => "",
                };
                let count = match items.iter().nth(1).map(|node| node.kind()) {
                    Some(NodeKind::Atom(token)) => token.text().parse().unwrap_or(0),
                    _ => 0,
                };
                (head, count)
            }
            NodeKind::Atom(_) => ("", 0),
        };
        if script_route::takes(&route, form) {
            if !models && script_route::serves_models(&route) && script_route::reads_model(form) {
                return Err(":produce-models is false".into());
            }
            script_route::validate_command(&route, form, &limits, session.runtime_resources())?;
            script_route::set_global_declarations(&mut route, false);
            script_route::set_ground_checks(
                &mut route,
                cfg!(feature = "certify") && track == "SingleQuery",
            );
            let cores = session.produce_unsat_cores().then_some(&limits);
            if let Some(reply) = script_route::serve_with_core_limits(
                &mut route,
                form,
                start_mode,
                ProofMode::Disabled,
                &limits,
                session.runtime_resources(),
                cores,
            ) {
                match reply {
                    Reply::Success => start_mode = false,
                    Reply::Status(mut status) => {
                        summary.routed_checks += 1;
                        if core_track && status == CheckStatus::Unsat {
                            summary.routed_core_replays += 1;
                            status = script_route::prepare_core(
                                &mut route,
                                &limits,
                                session.runtime_resources(),
                            );
                        }
                        summary.statuses.push(status);
                        start_mode = false;
                    }
                    Reply::Model(_) => {
                        if !models {
                            return Err(":produce-models is false".into());
                        }
                        summary.models += 1;
                    }
                    Reply::Values(values) => summary.values += values.len(),
                    Reply::Refused(message) | Reply::Internal(message) => return Err(message),
                    _ => {}
                }
                continue;
            }
        }
        #[cfg(feature = "certify")]
        if let Some(command) = core_command(form) {
            match command {
                CoreCommand::SetProduceUnsatCores(enabled) => {
                    session
                        .set_produce_unsat_cores(enabled)
                        .map_err(|error| format!("{error:?}"))?;
                    source = CaptureSource::default();
                    current_query = None;
                    core_ready = false;
                }
                CoreCommand::GetUnsatCore if !core_ready => {
                    let query = current_query.as_ref().ok_or("no current core query")?;
                    session
                        .checked_named_core(query, &source.forms.join("\n"), limits.clone())
                        .map_err(|error| format!("{error:?}"))?;
                    summary.native_core_replays += 1;
                    core_ready = true;
                }
                _ => {}
            }
            continue;
        }
        let records = if cfg!(feature = "certify") && session.produce_unsat_cores() {
            SourceRecords::Retained
        } else {
            SourceRecords::Omitted
        };
        let generation = session.query_generation();
        let result = if start_mode || session.config().logic == Logic::QfAx {
            execute_node(&mut session, form, limits.clone(), config, records)
        } else {
            execute_uf_node(&mut session, form, limits.clone(), config, records)
        };
        let outcome = match result {
            Ok(outcome) => outcome,
            Err(error) => {
                script_route::native_rejected(&mut route, form);
                return Err(format!("native command: {error:?}"));
            }
        };
        script_route::native_accepted(&mut route, form, generation != session.query_generation());
        match outcome {
            CommandOutcomeKind::Applied(applied) => {
                if session.produce_unsat_cores() {
                    source.accepted(text, Some(applied), count, &control)?;
                    #[cfg(feature = "certify")]
                    {
                        current_query = None;
                        core_ready = false;
                    }
                }
                match applied {
                    AppliedCommand::Reset => {
                        start_mode = true;
                        models = false;
                        source = CaptureSource::default();
                        #[cfg(feature = "certify")]
                        {
                            current_query = None;
                            core_ready = false;
                        }
                    }
                    AppliedCommand::ResetAssertions => {}
                    _ => start_mode = false,
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                if !start_mode {
                    return Err("set-logic outside start mode".into());
                }
                session
                    .set_logic(logic)
                    .map_err(|error| format!("{error:?}"))?;
                if session.produce_unsat_cores() {
                    source.accepted(text, None, 0, &control)?;
                }
                start_mode = false;
            }
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                let query = prepared.snapshot().cloned();
                let fallback = if head == "check-sat" && !session.produce_unsat_cores() {
                    query
                        .as_ref()
                        .filter(|query| script_route::needs_native_refutation(&route, query))
                        .cloned()
                } else {
                    None
                };
                let (result, panicked) = session.check_prepared_competition(prepared);
                if panicked {
                    return Err("native check panicked".into());
                }
                let mut status = result.map_err(|error| format!("{error:?}"))?;
                summary.native_checks += 1;
                if matches!(status, CheckStatus::Unknown(_)) && fallback.is_some() {
                    summary.native_fallbacks += 1;
                    if script_route::refute_native_prefix(
                        &mut route,
                        fallback.as_ref(),
                        &limits,
                        std::time::Duration::ZERO,
                        session.runtime_resources(),
                    ) {
                        status = CheckStatus::Unsat;
                    }
                }
                #[cfg(feature = "certify")]
                if core_track && status == CheckStatus::Unsat {
                    summary.native_core_replays += 1;
                    core_ready = if let Some(query) = query.as_ref() {
                        session
                            .checked_named_core(query, &source.forms.join("\n"), limits.clone())
                            .is_ok()
                    } else {
                        false
                    };
                    if !core_ready {
                        status = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
                    }
                }
                #[cfg(feature = "certify")]
                {
                    current_query = query;
                }
                summary.statuses.push(status);
                start_mode = false;
            }
            CommandOutcomeKind::Request(CommandRequest::GetModel) => {
                if !models {
                    return Err(":produce-models is false".into());
                }
                let handle = session
                    .current_model_handle()
                    .ok_or("no current sat model")?;
                session
                    .serialize_model(handle)
                    .map_err(|error| format!("{error:?}"))?;
                summary.models += 1;
            }
            CommandOutcomeKind::Request(CommandRequest::GetValue(terms)) => {
                if !models {
                    return Err(":produce-models is false".into());
                }
                let handle = session
                    .current_model_handle()
                    .ok_or("no current sat model")?;
                for term in terms {
                    control.poll().map_err(|error| format!("{error:?}"))?;
                    let value = session
                        .get_value(handle, term.term)
                        .map_err(|error| format!("{error:?}"))?;
                    session
                        .serialize_value(handle, value)
                        .map_err(|error| format!("{error:?}"))?;
                    summary.values += 1;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::GetValueReadback(terms)) => {
                if !models {
                    return Err(":produce-models is false".into());
                }
                let handle = session
                    .current_model_handle()
                    .ok_or("no current sat model")?;
                for term in terms {
                    control.poll().map_err(|error| format!("{error:?}"))?;
                    session
                        .get_value_readback(handle, &term)
                        .map_err(|error| format!("{error:?}"))?;
                    summary.values += 1;
                }
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::ProduceModels(enabled),
            )) => {
                if !start_mode {
                    return Err("produce-models outside start mode".into());
                }
                models = enabled;
            }
            CommandOutcomeKind::Request(CommandRequest::SetOption(
                OptionSetting::TimeoutMillis(_),
            )) => {
                return Err("capture requires no configured timeout".into());
            }
            CommandOutcomeKind::Request(CommandRequest::Exit) => return Ok(summary),
            _ => {}
        }
    }
}

#[test]
#[ignore]
fn capture_solver_certificates() {
    let path = std::env::var("BV_CHECK_INPUT").unwrap();
    assert!(std::path::Path::new(&path).is_absolute());
    let input = std::fs::read_to_string(path).unwrap();
    let track = std::env::var("BV_CHECK_TRACK").unwrap_or_else(|_| "SingleQuery".into());
    println!("collector-provenance\ttrack={track}\tcertify={}\tground-checks={}\tlimits=no-timeout\thistory=off\tfirst-passes=both\tcommand-sources=core-only\tprofile=native-api-replay", cfg!(feature="certify"), cfg!(feature="certify") && track == "SingleQuery");
    let summary = capture_script(&input, &track).unwrap();
    println!("collector-complete\t{summary:?}");
}

#[test]
fn collector_routed_mixed_check() {
    let summary = capture_script(
        "(set-logic QF_BVLRA)(assert false)(check-sat)",
        "SingleQuery",
    )
    .unwrap();
    assert_eq!(summary.routed_checks, 1);
    assert_eq!(summary.statuses, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn collector_native_fallback_check() {
    // The opaque producer `next` keeps the native check's finite-domain refutation out, so the
    // undecided native check falls back to the native-prefix refutation.
    let summary = capture_script("(set-logic QF_UFBV)(declare-sort S 0)(declare-const s S)(declare-fun next (S) S)(declare-fun value (S) (_ BitVec 8))(assert (= (value (next s)) #x01))(push 1)(assert (= (value (next s)) #x02))(check-sat)", "SingleQuery").unwrap();
    assert_eq!(summary.native_checks, 1);
    assert_eq!(summary.native_fallbacks, 1);
    assert_eq!(summary.statuses, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn collector_native_finite_domain_check() {
    // A scalar opaque query: the native check refutes it over its finite domain without the
    // fallback.
    let summary = capture_script("(set-logic QF_UFBV)(declare-sort S 0)(declare-const s S)(declare-fun value (S) (_ BitVec 8))(assert (= (value s) #x01))(push 1)(assert (= (value s) #x02))(check-sat)", "SingleQuery").unwrap();
    assert_eq!(summary.native_checks, 1);
    assert_eq!(summary.native_fallbacks, 0);
    assert_eq!(summary.statuses, [crate::session::CheckStatus::Unsat]);
}

#[test]
fn collector_serializes_native_model_and_values() {
    let summary = capture_script("(set-option :produce-models true)(set-logic QF_BV)(declare-const x (_ BitVec 2))(assert (= x #b01))(check-sat)(get-model)(get-value (x))", "ModelValidation").unwrap();
    assert_eq!(summary.native_checks, 1);
    assert_eq!(summary.models, 1);
    assert_eq!(summary.values, 1);
    assert_eq!(summary.statuses, [crate::session::CheckStatus::Sat]);
}

#[test]
fn collector_core_track_admission_and_replay() {
    let result = capture_script("(set-option :produce-unsat-cores true)(set-logic QF_BV)(declare-const x (_ BitVec 2))(assert (! (= x #b00) :named a))(assert (! (= x #b01) :named b))(check-sat)(get-unsat-core)", "UnsatCore");
    if cfg!(feature = "certify") {
        let summary = result.unwrap();
        assert_eq!(summary.native_core_replays, 1);
        assert_eq!(summary.statuses, [crate::session::CheckStatus::Unsat]);
    } else {
        assert_eq!(
            result.unwrap_err(),
            "native profile refuses UnsatCore without certify"
        );
    }
}
