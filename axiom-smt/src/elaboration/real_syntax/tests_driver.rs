use super::*;
use std::collections::BTreeMap;
use std::sync::Arc;

use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, Syntax};

/// A whole-file refusal: the command that stopped the walk and why.
#[derive(Debug)]
enum DriverRefusal {
    PushPop,
    UnknownCommand(String),
    UnknownSort(String),
    BadArgument,
    Prepare(PreparedRealSyntaxError),
    Reader(String),
}

/// The outcome of walking one file: counts, a stopped row, or a refusal.
#[derive(Debug)]
enum ProcessOutcome {
    /// The file read cleanly; the per-file counts.
    Counts(FileStats),
    /// A cooperative stop or an exhausted budget: a stopped row, never a refusal.
    Stopped(StoppedRow),
    /// A genuine refusal.
    Refused(DriverRefusal),
}

/// A stopped row: the reason a preparation stopped, or the bound it exhausted.
#[derive(Debug, PartialEq, Eq)]
struct StoppedRow {
    /// The stop reason; `Budget` for an exhausted node budget.
    reason: StoppedReason,
    /// The bound of an exhausted budget; absent for a plain stop.
    bound: Option<usize>,
}

/// The reason a preparation stopped or exhausted its budget.
#[derive(Debug, PartialEq, Eq)]
enum StoppedReason {
    Cancelled,
    TimedOut,
    ResourceExhausted,
    /// The node budget was exhausted.
    Budget,
}

/// Parse a sort name; declared sorts are looked up in the environment.
fn parse_sort(name: &str, env: &RealSyntaxEnvironment) -> Result<RealSyntaxSort, String> {
    match name {
        "Bool" => Ok(RealSyntaxSort::Boolean),
        "Real" => Ok(RealSyntaxSort::Real),
        other => {
            if let Some(&id) = env.sort_by_name.get(other) {
                Ok(RealSyntaxSort::Uninterpreted(id))
            } else {
                Err(other.to_string())
            }
        }
    }
}

/// The source text of one S-expression, for refusal records.
fn sexpr_text(form: &SExpr) -> String {
    match &form.kind {
        SExprKind::Atom(token) => token.text.clone(),
        SExprKind::List(children) => {
            let inner: Vec<String> = children.iter().map(sexpr_text).collect();
            format!("({})", inner.join(" "))
        }
    }
}

/// Per-file counts collected by the whole-file driver.
#[derive(Debug)]
struct FileStats {
    asserts: usize,
    nodes: usize,
    real_constants: usize,
    declared_functions: usize,
    declared_sorts: usize,
    declared_definitions: usize,
    /// Core operators by source spelling.
    operators: BTreeMap<&'static str, usize>,
    /// Comparison atoms by relation spelling.
    atoms: BTreeMap<&'static str, usize>,
    longest_literal: usize,
    /// Every comparison atom is a difference of a variable and a constant.
    all_difference: bool,
    has_product_or_division: bool,
    /// The declared status from `set-info :status`, if present.
    declared_status: Option<String>,
}

impl Default for FileStats {
    fn default() -> Self {
        Self {
            asserts: 0,
            nodes: 0,
            real_constants: 0,
            declared_functions: 0,
            declared_sorts: 0,
            declared_definitions: 0,
            operators: BTreeMap::new(),
            atoms: BTreeMap::new(),
            longest_literal: 0,
            all_difference: true,
            has_product_or_division: false,
            declared_status: None,
        }
    }
}

/// The source spelling of a core operator, for operator counts; `None` for non-operators.
fn count_operator(operator: RealSyntaxOperator) -> Option<&'static str> {
    match operator {
        RealSyntaxOperator::IntegerDiv
        | RealSyntaxOperator::Mod
        | RealSyntaxOperator::Abs
        | RealSyntaxOperator::Divisible => panic!("Integer operator in Real-only driver"),
        RealSyntaxOperator::Add => Some("+"),
        RealSyntaxOperator::Sub => Some("-"),
        RealSyntaxOperator::Mul => Some("*"),
        RealSyntaxOperator::Div => Some("/"),
        RealSyntaxOperator::Ite => Some("ite"),
        RealSyntaxOperator::Not => Some("not"),
        RealSyntaxOperator::And => Some("and"),
        RealSyntaxOperator::Or => Some("or"),
        RealSyntaxOperator::Xor => Some("xor"),
        RealSyntaxOperator::Implies => Some("=>"),
        RealSyntaxOperator::Lt => Some("<"),
        RealSyntaxOperator::Leq => Some("<="),
        RealSyntaxOperator::Gt => Some(">"),
        RealSyntaxOperator::Geq => Some(">="),
        RealSyntaxOperator::Equal => Some("="),
        RealSyntaxOperator::Distinct => Some("distinct"),
        RealSyntaxOperator::True | RealSyntaxOperator::False => None,
        RealSyntaxOperator::Symbol(_) | RealSyntaxOperator::DefinedFunction(_) => None,
    }
}

/// The relation spelling of a comparison atom, if any.
fn count_relation(operator: RealSyntaxOperator) -> Option<&'static str> {
    match operator {
        RealSyntaxOperator::Lt => Some("<"),
        RealSyntaxOperator::Leq => Some("<="),
        RealSyntaxOperator::Gt => Some(">"),
        RealSyntaxOperator::Geq => Some(">="),
        RealSyntaxOperator::Equal => Some("="),
        RealSyntaxOperator::Distinct => Some("distinct"),
        _ => None,
    }
}

/// A difference-logic atom: a comparison whose one side is an n-ary
/// subtraction and the other side is a constant literal, e.g. `(<= (- x y) 5)`.
fn is_difference_atom(graph: &PreparedRealSyntaxGraph, children: &[usize]) -> bool {
    if children.len() != 2 {
        return false;
    }
    let [a, b] = children else {
        return false;
    };
    let is_const = |id: usize| graph.nodes[id].constant().is_some();
    let is_diff = |id: usize| {
        matches!(
            &graph.nodes[id],
            PreparedRealSyntaxNode::Application {
                operator: RealSyntaxOperator::Sub,
                children,
                ..
            } if children.len() >= 2
        )
    };
    (is_const(*a) && is_diff(*b)) || (is_const(*b) && is_diff(*a))
}

/// Count a prepared graph's literals, operators, and atoms into the stats.
fn count_graph(graph: &PreparedRealSyntaxGraph, stats: &mut FileStats) {
    for node in &graph.nodes {
        match node {
            PreparedRealSyntaxNode::IntegerLiteral { .. }
            | PreparedRealSyntaxNode::IndexedApplication { .. } => {
                panic!("Integer node in Real-only driver")
            }
            PreparedRealSyntaxNode::Annotated { .. } => {}
            PreparedRealSyntaxNode::Literal { spelling, .. } => {
                stats.real_constants += 1;
                stats.longest_literal = stats.longest_literal.max(spelling.len());
            }
            PreparedRealSyntaxNode::Application {
                operator, children, ..
            } => {
                if let Some(text) = count_operator(*operator) {
                    *stats.operators.entry(text).or_default() += 1;
                }
                if matches!(operator, RealSyntaxOperator::Mul | RealSyntaxOperator::Div) {
                    stats.has_product_or_division = true;
                }
                if let Some(relation) = count_relation(*operator) {
                    *stats.atoms.entry(relation).or_default() += 1;
                    let difference = is_difference_atom(graph, children);
                    if !difference {
                        stats.all_difference = false;
                    }
                }
            }
            PreparedRealSyntaxNode::Argument { .. } => {}
            PreparedRealSyntaxNode::Bound { .. } | PreparedRealSyntaxNode::Quantifier { .. } => {
                panic!("quantified node in quantifier-free driver")
            }
        }
    }
}

/// The text of an atom S-expression, or a refusal if it is not an atom.
fn atom_text(form: &SExpr) -> Result<&str, DriverRefusal> {
    match &form.kind {
        SExprKind::Atom(token) => Ok(token.text.as_str()),
        SExprKind::List(_) => Err(DriverRefusal::BadArgument),
    }
}

/// The text of an atom S-expression, or `None` if it is a list.
fn token_text(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token) => Some(token.text.as_str()),
        SExprKind::List(_) => None,
    }
}

/// The sorts of a list of sort names, each looked up in the environment.
fn list_sorts(
    form: &SExpr,
    env: &RealSyntaxEnvironment,
) -> Result<Vec<RealSyntaxSort>, DriverRefusal> {
    match &form.kind {
        SExprKind::List(children) => children
            .iter()
            .map(|child| parse_sort(atom_text(child)?, env).map_err(DriverRefusal::UnknownSort))
            .collect(),
        SExprKind::Atom(_) => Err(DriverRefusal::BadArgument),
    }
}

/// The `(name sort)` parameters of a `define-fun`.
fn define_params(
    form: &SExpr,
    env: &RealSyntaxEnvironment,
) -> Result<Vec<(Arc<str>, RealSyntaxSort)>, DriverRefusal> {
    match &form.kind {
        SExprKind::List(children) => {
            let mut params = Vec::new();
            for child in children {
                match &child.kind {
                    SExprKind::List(pair) if pair.len() == 2 => {
                        let name = atom_text(&pair[0])?.to_string();
                        let sort = parse_sort(atom_text(&pair[1])?, env)
                            .map_err(DriverRefusal::UnknownSort)?;
                        params.push((Arc::from(name), sort));
                    }
                    _ => return Err(DriverRefusal::BadArgument),
                }
            }
            Ok(params)
        }
        SExprKind::Atom(_) => Ok(Vec::new()),
    }
}

/// Walk one top-level command, updating the environment and stats.
fn command(
    form: &SExpr,
    env: &mut RealSyntaxEnvironment,
    stats: &mut FileStats,
    assert_forms: &mut Vec<SExpr>,
) -> Result<(), DriverRefusal> {
    let (name, args) = match &form.kind {
        SExprKind::List(children) if !children.is_empty() => {
            let head = match &children[0].kind {
                SExprKind::Atom(token) => token.text.as_str(),
                SExprKind::List(_) => return Err(DriverRefusal::UnknownCommand(sexpr_text(form))),
            };
            (head, &children[1..])
        }
        _ => return Err(DriverRefusal::UnknownCommand(sexpr_text(form))),
    };
    match name {
        "set-info" => {
            // Record the declared status (set-info :status sat|unsat|unknown).
            if args.len() == 2 {
                if let Some(key) = token_text(&args[0]) {
                    if key == ":status" {
                        if let Some(value) = token_text(&args[1]) {
                            stats.declared_status = Some(value.to_string());
                        }
                    }
                }
            }
            Ok(())
        }
        "set-option" | "check-sat" | "exit" | "get-model" | "get-info" | "echo" => Ok(()),
        "set-logic" => {
            env.logic = match atom_text(args.first().ok_or(DriverRefusal::BadArgument)?)? {
                "QF_LRA" => RealSyntaxLogic::QfLra,
                "QF_UFLRA" => RealSyntaxLogic::QfUflra,
                "QF_RDL" => RealSyntaxLogic::QfRdl,
                _ => return Err(DriverRefusal::BadArgument),
            };
            Ok(())
        }
        "declare-sort" => {
            if args.len() != 2 {
                return Err(DriverRefusal::BadArgument);
            }
            let sort_name = atom_text(&args[0])?;
            let arity = match &args[1].kind {
                SExprKind::Atom(token) => token
                    .text
                    .parse::<usize>()
                    .map_err(|_| DriverRefusal::BadArgument)?,
                SExprKind::List(_) => return Err(DriverRefusal::BadArgument),
            };
            if arity != 0 {
                return Err(DriverRefusal::BadArgument);
            }
            if env.sort_by_name.contains_key(sort_name)
                || matches!(sort_name, "Int" | "Bool" | "Real")
            {
                return Err(DriverRefusal::Prepare(PreparedRealSyntaxError {
                    span: args[0].span.clone(),
                    kind: RealSyntaxErrorKind::DuplicateDeclaration {
                        namespace: "sort",
                        name: Arc::from(sort_name),
                    },
                }));
            }
            env.add_sort(Arc::from(sort_name));
            stats.declared_sorts += 1;
            Ok(())
        }
        "declare-fun" => {
            if args.len() != 3 {
                return Err(DriverRefusal::BadArgument);
            }
            let sort_name = atom_text(&args[0])?;
            let arg_sorts = list_sorts(&args[1], env)?;
            let result =
                parse_sort(atom_text(&args[2])?, env).map_err(DriverRefusal::UnknownSort)?;
            if env.symbol_by_name.contains_key(sort_name)
                || env.definition_by_name.contains_key(sort_name)
                || super::heads::admitted(sort_name, env).is_some()
            {
                return Err(DriverRefusal::Prepare(PreparedRealSyntaxError {
                    span: args[0].span.clone(),
                    kind: RealSyntaxErrorKind::DuplicateDeclaration {
                        namespace: "function",
                        name: Arc::from(sort_name),
                    },
                }));
            }
            env.add_symbol(Arc::from(sort_name), arg_sorts, result);
            stats.declared_functions += 1;
            Ok(())
        }
        "declare-const" => {
            if args.len() != 2 {
                return Err(DriverRefusal::BadArgument);
            }
            let sort_name = atom_text(&args[0])?;
            let result =
                parse_sort(atom_text(&args[1])?, env).map_err(DriverRefusal::UnknownSort)?;
            if env.symbol_by_name.contains_key(sort_name)
                || env.definition_by_name.contains_key(sort_name)
                || super::heads::admitted(sort_name, env).is_some()
            {
                return Err(DriverRefusal::Prepare(PreparedRealSyntaxError {
                    span: args[0].span.clone(),
                    kind: RealSyntaxErrorKind::DuplicateDeclaration {
                        namespace: "function",
                        name: Arc::from(sort_name),
                    },
                }));
            }
            env.add_symbol(Arc::from(sort_name), Vec::new(), result);
            stats.declared_functions += 1;
            Ok(())
        }
        "define-fun" => {
            if args.len() != 4 {
                return Err(DriverRefusal::BadArgument);
            }
            let sort_name = atom_text(&args[0])?;
            let params = define_params(&args[1], env)?;
            let result =
                parse_sort(atom_text(&args[2])?, env).map_err(DriverRefusal::UnknownSort)?;
            if env.symbol_by_name.contains_key(sort_name)
                || env.definition_by_name.contains_key(sort_name)
                || super::heads::admitted(sort_name, env).is_some()
            {
                return Err(DriverRefusal::Prepare(PreparedRealSyntaxError {
                    span: args[0].span.clone(),
                    kind: RealSyntaxErrorKind::DuplicateDeclaration {
                        namespace: "function",
                        name: Arc::from(sort_name),
                    },
                }));
            }
            env.add_definition(Arc::from(sort_name), params, result, args[3].clone());
            stats.declared_definitions += 1;
            Ok(())
        }
        "assert" => {
            if args.len() != 1 {
                return Err(DriverRefusal::BadArgument);
            }
            stats.asserts += 1;
            assert_forms.push(args[0].clone());
            Ok(())
        }
        "push" | "pop" => Err(DriverRefusal::PushPop),
        _ => Err(DriverRefusal::UnknownCommand(name.to_string())),
    }
}

/// Walk one file's commands; the counts, a stopped row, or the refusal.
fn process_file(path: &str, control: &CheckControl, node_budget: usize) -> ProcessOutcome {
    let bytes = match std::fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) => return ProcessOutcome::Refused(DriverRefusal::Reader(e.to_string())),
    };
    let source = match String::from_utf8(bytes) {
        Ok(source) => source,
        Err(e) => return ProcessOutcome::Refused(DriverRefusal::Reader(e.to_string())),
    };
    process_source(&source, control, node_budget)
}

/// Walk one source's commands; the counts, a stopped row, or the refusal.
fn process_source(source: &str, control: &CheckControl, node_budget: usize) -> ProcessOutcome {
    let mut reader = SExprReader::new(source.to_string());
    if let Err(e) = reader.feed(source.as_bytes()) {
        return ProcessOutcome::Refused(DriverRefusal::Reader(format!("{e:?}")));
    }
    reader.finish();
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    let mut stats = FileStats::default();
    let mut assert_forms: Vec<SExpr> = Vec::new();
    loop {
        let form = match reader.next_form() {
            Ok(ReadOutcome::Item(form)) => form,
            Ok(ReadOutcome::NeedMore) => {
                return ProcessOutcome::Refused(DriverRefusal::Reader(
                    "need more after feed".to_string(),
                ))
            }
            Ok(ReadOutcome::Eof) => break,
            Err(e) => return ProcessOutcome::Refused(DriverRefusal::Reader(format!("{e:?}"))),
        };
        if let Err(refusal) = command(&form, &mut env, &mut stats, &mut assert_forms) {
            return ProcessOutcome::Refused(refusal);
        }
    }
    // The definition bodies are prepared once; each assertion is prepared
    // without re-preparing them, so the counts are not inflated by the bodies.
    let body = match prepare_definitions_only(&env, control, node_budget) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        outcome => return outcome_after_prepare(outcome),
    };
    stats.nodes += body.nodes.len();
    count_graph(&body, &mut stats);
    for form in assert_forms.iter() {
        let syntax = Syntax::from_tree(form);
        match prepare_term(syntax.root(), &env, control, node_budget) {
            RealSyntaxOutcome::Prepared(graph) => {
                stats.nodes += graph.nodes.len();
                count_graph(&graph, &mut stats);
            }
            outcome => return outcome_after_prepare(outcome),
        }
    }
    ProcessOutcome::Counts(stats)
}

/// The stopped or refused outcome for a reader result that is not a prepared graph.
fn outcome_after_prepare(outcome: RealSyntaxOutcome) -> ProcessOutcome {
    match outcome {
        RealSyntaxOutcome::Stopped(reason) => {
            let reason = match reason {
                StopReason::Cancelled => StoppedReason::Cancelled,
                StopReason::TimedOut => StoppedReason::TimedOut,
                StopReason::ResourceExhausted(_) => StoppedReason::ResourceExhausted,
            };
            ProcessOutcome::Stopped(StoppedRow {
                reason,
                bound: None,
            })
        }
        RealSyntaxOutcome::Incomplete { bound } => ProcessOutcome::Stopped(StoppedRow {
            reason: StoppedReason::Budget,
            bound: Some(bound),
        }),
        RealSyntaxOutcome::Error(error) => ProcessOutcome::Refused(DriverRefusal::Prepare(error)),
        RealSyntaxOutcome::Prepared(_) => unreachable!("prepared is handled by the caller"),
    }
}

/// The stop reason's stable name, for the stopped row.
fn stop_reason_name(reason: &StoppedReason) -> &'static str {
    match reason {
        StoppedReason::Cancelled => "cancelled",
        StoppedReason::TimedOut => "timed-out",
        StoppedReason::ResourceExhausted => "resource-exhausted",
        StoppedReason::Budget => "budget",
    }
}

/// The refusal's short tag, for the per-file row.
fn refusal_tag(refusal: &DriverRefusal) -> &'static str {
    match refusal {
        DriverRefusal::PushPop => "push-pop",
        DriverRefusal::UnknownCommand(_) => "unknown-command",
        DriverRefusal::UnknownSort(_) => "unknown-sort",
        DriverRefusal::BadArgument => "bad-argument",
        DriverRefusal::Prepare(_) => "prepare",
        DriverRefusal::Reader(_) => "reader",
    }
}

/// The process's peak virtual memory in KiB, from `/proc/self/status`.
fn peak_memory_kib() -> u64 {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    status
        .lines()
        .find_map(|line| line.strip_prefix("VmPeak:"))
        .and_then(|rest| rest.trim().strip_suffix(" kB"))
        .and_then(|kb| kb.parse::<u64>().ok())
        .unwrap_or(0)
}

/// Whole-file driver: one file named by `REAL_TEXT_FILE`, one row to `REAL_TEXT_OUT`.
#[test]
#[ignore]
fn real_text_file_driver() {
    use std::time::Instant;
    let path = std::env::var("REAL_TEXT_FILE").unwrap();
    let out_dir = std::env::var("REAL_TEXT_OUT").unwrap();
    let shard = std::env::var("REAL_TEXT_SHARD")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(0);
    std::fs::create_dir_all(&out_dir).unwrap();
    let out = format!("{out_dir}/rows.shard{shard}.jsonl");
    let start = Instant::now();
    let control = CheckControl::new(&CheckLimits::default());
    let line = match process_file(&path, &control, 10_000_000) {
        ProcessOutcome::Counts(stats) => {
            let operators = stats
                .operators
                .iter()
                .map(|(k, v)| format!("{k}:{v}"))
                .collect::<Vec<_>>()
                .join(",");
            let atoms = stats
                .atoms
                .iter()
                .map(|(k, v)| format!("{k}:{v}"))
                .collect::<Vec<_>>()
                .join(",");
            let declared = stats.declared_status.as_deref().unwrap_or("none");
            let elapsed = start.elapsed().as_millis() as u64;
            format!(
                "{{\"file\":\"{path}\",\"status\":\"read\",\"declared\":\"{declared}\",\
                \"asserts\":{},\"nodes\":{},\"real_constants\":{},\"declared_functions\":{},\
                \"declared_sorts\":{},\"declared_definitions\":{},\"operators\":\"{operators}\",\
                \"atoms\":\"{atoms}\",\"longest_literal\":{},\"all_difference\":{},\
                \"has_product_or_division\":{},\"elapsed_ms\":{},\"peak_mem_kib\":{}}}",
                stats.asserts,
                stats.nodes,
                stats.real_constants,
                stats.declared_functions,
                stats.declared_sorts,
                stats.declared_definitions,
                stats.longest_literal,
                stats.all_difference,
                stats.has_product_or_division,
                elapsed,
                peak_memory_kib()
            )
        }
        ProcessOutcome::Stopped(row) => {
            let reason = stop_reason_name(&row.reason);
            let bound = row.bound.map_or("none".to_string(), |b| b.to_string());
            let elapsed = start.elapsed().as_millis() as u64;
            format!(
                "{{\"file\":\"{path}\",\"status\":\"stopped\",\"reason\":\"{reason}\",\
                \"bound\":\"{bound}\",\"elapsed_ms\":{},\"peak_mem_kib\":{}}}",
                elapsed,
                peak_memory_kib()
            )
        }
        ProcessOutcome::Refused(refusal) => {
            let detail = match &refusal {
                DriverRefusal::Prepare(error) => format!("{error:?}"),
                DriverRefusal::Reader(detail) => detail.clone(),
                DriverRefusal::UnknownCommand(name) => name.clone(),
                DriverRefusal::UnknownSort(name) => name.clone(),
                DriverRefusal::PushPop => "push or pop".to_string(),
                DriverRefusal::BadArgument => "bad argument".to_string(),
            };
            let elapsed = start.elapsed().as_millis() as u64;
            format!(
                "{{\"file\":\"{path}\",\"status\":\"refused\",\"tag\":\"{}\",\"detail\":\"{}\",\
                \"elapsed_ms\":{},\"peak_mem_kib\":{}}}",
                refusal_tag(&refusal),
                detail.replace('\\', "\\\\").replace('"', "\\\""),
                elapsed,
                peak_memory_kib()
            )
        }
    };
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&out)
        .unwrap();
    use std::io::Write;
    file.write_all(line.as_bytes()).unwrap();
    file.write_all(b"\n").unwrap();
}

/// A cooperative stop is a stopped row with the reason, never a refusal.
#[test]
fn a_stop_is_a_stopped_row_not_a_refusal() {
    let source = "(set-logic QF_LRA)\n(declare-const x Bool)\n(assert x)\n(check-sat)\n";
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    let control = CheckControl::new(&limits);
    match process_source(source, &control, 10_000_000) {
        ProcessOutcome::Stopped(row) => {
            assert_eq!(row.reason, StoppedReason::TimedOut);
            assert_eq!(row.bound, None);
        }
        other => panic!("a stop is a stopped row, never a refusal: {other:?}"),
    }
}

/// An exhausted node budget is a stopped row with the bound, never a refusal.
#[test]
fn an_exhausted_budget_is_a_stopped_row_not_a_refusal() {
    let source = "(set-logic QF_LRA)\n(declare-const x Bool)\n(assert x)\n(check-sat)\n";
    let control = CheckControl::new(&CheckLimits::default());
    match process_source(source, &control, 0) {
        ProcessOutcome::Stopped(row) => {
            assert_eq!(row.reason, StoppedReason::Budget);
            assert_eq!(row.bound, Some(0));
        }
        other => panic!("an exhausted budget is a stopped row, never a refusal: {other:?}"),
    }
}

#[test]
fn arithmetic_composite_refutes_only_its_own_live_source() {
    let source = "(set-logic QF_LRA)(assert (forall ((x Real)) (> x x)))";
    let receipt = super::quantified::check(
        source,
        false,
        std::rc::Rc::new(crate::check_control::CheckControl::new(
            &crate::query::CheckLimits::default(),
        )),
    )
    .unwrap()
    .unwrap();
    assert!(receipt.matches(source));
    assert!(!receipt.matches("(set-logic QF_LRA)(assert true)"));
}
