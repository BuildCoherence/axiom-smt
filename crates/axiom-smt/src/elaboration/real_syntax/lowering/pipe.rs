//! The pipe: reader -> lowering -> `freeze_real_problem`, on whole files.
//!
//! The manual library pass, as the bit-vector lane's pipe: per file
//! `LOWERED (nodes, atoms by relation)` | `REFUSED (the typed refusal and its
//! form)` | `STOPPED`; per library the counts by refusal are the list of what
//! the trunk still lacks.

use std::collections::BTreeMap;
use std::io::Read;
use std::sync::Arc;
#[cfg(test)]
use std::time::Duration;

use super::super::{
    prepare_definitions_only, prepare_term, PreparedRealSyntaxError, PreparedRealSyntaxGraph,
    RealSyntaxEnvironment, RealSyntaxLogic, RealSyntaxOutcome, RealSyntaxSort,
};
use super::{Breakage, Failure, Lowered, Refusal};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrKind, RealComparison, RealError, RealKind, RealProblem};
#[cfg(test)]
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::term::{Context, Operator as Ground, Sort as EngineSort};

#[derive(Debug)]
pub(crate) enum PipeFailure {
    Reader(String),
    PushPop,
    /// A `set-logic` outside the real logics.
    Logic(String),
    UnknownCommand(String),
    UnknownSort(String),
    BadArgument,
    /// A reader-level refusal, with the offending form's text.
    Preparation {
        error: PreparedRealSyntaxError,
        form: String,
    },
    Lowering(Failure),
    /// The kinds' own source check refused a frozen node.
    NotAdmittedToday(RealError),
    Stopped(crate::check_control::StopReason),
    Incomplete {
        bound: usize,
    },
}

pub(crate) struct Parsed {
    pub(in crate::elaboration::real_syntax) environment: RealSyntaxEnvironment,
    pub(in crate::elaboration::real_syntax) forms: Vec<SExpr>,
}

impl Parsed {
    pub(crate) fn forms(&self) -> &[SExpr] {
        &self.forms
    }

    /// The declarations and definitions the commands made.
    pub(crate) fn environment(&self) -> &RealSyntaxEnvironment {
        &self.environment
    }
}

/// The text of one S-expression, for refusal records.
fn sexpr_text(form: &SExpr) -> String {
    match &form.kind {
        SExprKind::Atom(token) => token.text.to_string(),
        SExprKind::List(children) => {
            let inner: Vec<String> = children.iter().map(sexpr_text).collect();
            format!("({})", inner.join(" "))
        }
    }
}

fn token_text(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token) => Some(token.text.as_str()),
        SExprKind::List(_) => None,
    }
}

fn parse_sort(name: &str, env: &RealSyntaxEnvironment) -> Result<RealSyntaxSort, String> {
    match name {
        "Bool" => Ok(RealSyntaxSort::Boolean),
        "Real" => Ok(RealSyntaxSort::Real),
        "Int" if env.logic.is_integer() => Ok(RealSyntaxSort::Integer),
        other => {
            if let Some(&id) = env.sort_by_name.get(other) {
                Ok(RealSyntaxSort::Uninterpreted(id))
            } else {
                Err(other.to_string())
            }
        }
    }
}

/// Walk one top-level command: declarations into the environment, asserts
/// collected.
pub(super) fn command(
    mut form: SExpr,
    env: &mut RealSyntaxEnvironment,
    forms: &mut Vec<SExpr>,
) -> Result<(), PipeFailure> {
    let form_text = || sexpr_text(&form);
    let (name, args) = match &form.kind {
        SExprKind::List(children) if !children.is_empty() => {
            let head = match &children[0].kind {
                SExprKind::Atom(token) => token.text.as_str(),
                SExprKind::List(_) => return Err(PipeFailure::UnknownCommand(form_text())),
            };
            (head, &children[1..])
        }
        _ => return Err(PipeFailure::UnknownCommand(form_text())),
    };
    match name {
        "set-info" | "set-option" | "check-sat" | "exit" | "get-model" | "get-info" | "echo" => {
            Ok(())
        }
        "set-logic" => {
            let logic = args.first().and_then(token_text);
            // An environment read for the integer lane stays among the integer logics.
            env.logic = match (logic, env.logic.is_integer()) {
                (Some("QF_NIA"), true) if env.logic == RealSyntaxLogic::QfNia => {
                    RealSyntaxLogic::QfNia
                }
                (Some("QF_NRA"), false) if env.logic == RealSyntaxLogic::QfNra => {
                    RealSyntaxLogic::QfNra
                }
                (Some("QF_LRA"), false) => RealSyntaxLogic::QfLra,
                (Some("QF_RDL"), false) => RealSyntaxLogic::QfRdl,
                (Some("QF_UFLRA"), false) => RealSyntaxLogic::QfUflra,
                (Some("QF_LIA"), true) => RealSyntaxLogic::QfLia,
                (Some("QF_IDL"), true) => RealSyntaxLogic::QfIdl,
                (Some("QF_UFLIA"), true) => RealSyntaxLogic::QfUflia,
                (Some("QF_UFIDL"), true) => RealSyntaxLogic::QfUfidl,
                _ => return Err(PipeFailure::Logic(logic.unwrap_or("").to_string())),
            };
            Ok(())
        }
        "declare-sort" => {
            if args.len() != 2 {
                return Err(PipeFailure::BadArgument);
            }
            let sort_name = token_text(&args[0]).ok_or(PipeFailure::BadArgument)?;
            let arity = token_text(&args[1])
                .and_then(|text| text.parse::<usize>().ok())
                .ok_or(PipeFailure::BadArgument)?;
            if arity != 0 {
                return Err(PipeFailure::BadArgument);
            }
            env.add_sort(Arc::from(sort_name));
            Ok(())
        }
        "declare-fun" => {
            if args.len() != 3 {
                return Err(PipeFailure::BadArgument);
            }
            let name = token_text(&args[0]).ok_or(PipeFailure::BadArgument)?;
            let arg_sorts = match &args[1].kind {
                SExprKind::List(children) => children
                    .iter()
                    .map(|child| {
                        parse_sort(token_text(child).ok_or(PipeFailure::BadArgument)?, env)
                            .map_err(PipeFailure::UnknownSort)
                    })
                    .collect::<Result<Vec<_>, _>>()?,
                SExprKind::Atom(_) => return Err(PipeFailure::BadArgument),
            };
            let result = parse_sort(token_text(&args[2]).ok_or(PipeFailure::BadArgument)?, env)
                .map_err(PipeFailure::UnknownSort)?;
            env.add_symbol(Arc::from(name), arg_sorts, result);
            Ok(())
        }
        "declare-const" => {
            if args.len() != 2 {
                return Err(PipeFailure::BadArgument);
            }
            let name = token_text(&args[0]).ok_or(PipeFailure::BadArgument)?;
            let result = parse_sort(token_text(&args[1]).ok_or(PipeFailure::BadArgument)?, env)
                .map_err(PipeFailure::UnknownSort)?;
            env.add_symbol(Arc::from(name), Vec::new(), result);
            Ok(())
        }
        "define-fun" => {
            if args.len() != 4 {
                return Err(PipeFailure::BadArgument);
            }
            let name = token_text(&args[0]).ok_or(PipeFailure::BadArgument)?;
            let params = match &args[1].kind {
                SExprKind::List(children) => {
                    let mut params = Vec::new();
                    for child in children {
                        match &child.kind {
                            SExprKind::List(pair) if pair.len() == 2 => {
                                let parameter =
                                    token_text(&pair[0]).ok_or(PipeFailure::BadArgument)?;
                                let sort = parse_sort(
                                    token_text(&pair[1]).ok_or(PipeFailure::BadArgument)?,
                                    env,
                                )
                                .map_err(PipeFailure::UnknownSort)?;
                                params.push((Arc::from(parameter), sort));
                            }
                            _ => return Err(PipeFailure::BadArgument),
                        }
                    }
                    params
                }
                SExprKind::Atom(_) => Vec::new(),
            };
            let result = parse_sort(token_text(&args[2]).ok_or(PipeFailure::BadArgument)?, env)
                .map_err(PipeFailure::UnknownSort)?;
            env.add_definition(Arc::from(name), params, result, args[3].clone());
            Ok(())
        }
        "assert" => {
            if args.len() != 1 {
                return Err(PipeFailure::BadArgument);
            }
            let SExprKind::List(children) = &mut form.kind else {
                unreachable!("a command is a list")
            };
            forms.push(children.swap_remove(1));
            Ok(())
        }
        "push" | "pop" => Err(PipeFailure::PushPop),
        _ => Err(PipeFailure::UnknownCommand(name.to_string())),
    }
}

/// Read one file: commands into the environment, asserts collected.
pub(crate) fn read(input: &mut impl Read, control: &CheckControl) -> Result<Parsed, PipeFailure> {
    read_in(input, control, RealSyntaxLogic::QfLra)
}

/// Read one file of the integer lane, which decides `logic` unless the file sets another integer logic.
pub(crate) fn read_integer(
    input: &mut impl Read,
    control: &CheckControl,
    logic: RealSyntaxLogic,
) -> Result<Parsed, PipeFailure> {
    read_in(input, control, logic)
}

fn read_in(
    input: &mut impl Read,
    control: &CheckControl,
    logic: RealSyntaxLogic,
) -> Result<Parsed, PipeFailure> {
    let mut bytes = Vec::new();
    input
        .read_to_end(&mut bytes)
        .map_err(|error| PipeFailure::Reader(error.to_string()))?;
    let source =
        String::from_utf8(bytes).map_err(|error| PipeFailure::Reader(error.to_string()))?;
    let mut reader = SExprReader::new("real.smt2");
    reader
        .feed(source.as_bytes())
        .map_err(|error| PipeFailure::Reader(format!("{error:?}")))?;
    reader.finish();
    let mut environment = RealSyntaxEnvironment::new(logic);
    let mut forms: Vec<SExpr> = Vec::new();
    loop {
        control.poll().map_err(PipeFailure::Stopped)?;
        match reader
            .next_form()
            .map_err(|error| PipeFailure::Reader(format!("{error:?}")))?
        {
            ReadOutcome::Item(form) => command(form, &mut environment, &mut forms)?,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => {
                return Err(PipeFailure::Reader("need more after feed".to_string()))
            }
        }
    }
    Ok(Parsed { environment, forms })
}

pub(in crate::elaboration::real_syntax) fn read_nonlinear(
    input: &mut impl Read,
    control: &CheckControl,
    logic: RealSyntaxLogic,
) -> Result<Parsed, PipeFailure> {
    read_in(input, control, logic)
}

/// Prepare, lower, and freeze: the pipe as far as it goes today.
pub(crate) fn run(
    parsed: &Parsed,
    control: &CheckControl,
    node_budget: usize,
    breakage: Breakage,
) -> Result<(Context, IrArena, Lowered, RealProblem), PipeFailure> {
    let prepared = prepare(parsed, control, node_budget)?;
    lower_prepared(parsed, &prepared, control, node_budget, breakage)
}

/// The prepared definitions and one prepared graph per assertion.
pub(crate) struct Prepared {
    definitions: PreparedRealSyntaxGraph,
    graphs: Vec<PreparedRealSyntaxGraph>,
}

impl Prepared {
    /// The prepared definitions every assertion graph calls into.
    pub(crate) fn definitions(&self) -> &PreparedRealSyntaxGraph {
        &self.definitions
    }

    /// One prepared graph per assertion, in order.
    pub(crate) fn graphs(&self) -> &[PreparedRealSyntaxGraph] {
        &self.graphs
    }
}

/// The reader's preparation of the definitions and every assertion.
pub(crate) fn prepare(
    parsed: &Parsed,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Prepared, PipeFailure> {
    let definitions: PreparedRealSyntaxGraph =
        match prepare_definitions_only(&parsed.environment, control, node_budget) {
            RealSyntaxOutcome::Prepared(graph) => graph,
            RealSyntaxOutcome::Error(error) => {
                return Err(PipeFailure::Preparation {
                    error,
                    form: "<define-fun body>".to_string(),
                })
            }
            RealSyntaxOutcome::Stopped(reason) => return Err(PipeFailure::Stopped(reason)),
            RealSyntaxOutcome::Incomplete { bound } => {
                return Err(PipeFailure::Incomplete { bound })
            }
        };
    let mut graphs: Vec<PreparedRealSyntaxGraph> = Vec::new();
    for form in &parsed.forms {
        let syntax = crate::reader::Syntax::from_tree(form);
        match prepare_term(syntax.root(), &parsed.environment, control, node_budget) {
            RealSyntaxOutcome::Prepared(graph) => graphs.push(graph),
            RealSyntaxOutcome::Error(error) => {
                return Err(PipeFailure::Preparation {
                    error,
                    form: sexpr_text(form),
                })
            }
            RealSyntaxOutcome::Stopped(reason) => return Err(PipeFailure::Stopped(reason)),
            RealSyntaxOutcome::Incomplete { bound } => {
                return Err(PipeFailure::Incomplete { bound })
            }
        }
    }
    Ok(Prepared {
        definitions,
        graphs,
    })
}

/// Lower the prepared graphs and freeze the lowered roots.
pub(crate) fn lower_prepared(
    parsed: &Parsed,
    prepared: &Prepared,
    control: &CheckControl,
    node_budget: usize,
    breakage: Breakage,
) -> Result<(Context, IrArena, Lowered, RealProblem), PipeFailure> {
    let Prepared {
        definitions,
        graphs,
    } = prepared;
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort())
        .map_err(|error| PipeFailure::Lowering(Failure::Refused(Refusal::Engine(error.into()))))?;
    let lowered = super::lower_broken(
        definitions,
        graphs,
        &parsed.environment,
        &mut context,
        &mut arena,
        control,
        node_budget,
        breakage,
    )
    .map_err(PipeFailure::Lowering)?;
    control.poll().map_err(PipeFailure::Stopped)?;
    let problem = arena
        .freeze_real_problem(&lowered.roots)
        .map_err(PipeFailure::NotAdmittedToday)?;
    Ok((context, arena, lowered, problem))
}

/// The frozen problem's atoms by relation spelling.
pub(super) fn atoms_by_relation(
    problem: &RealProblem,
    boolean: EngineSort,
) -> BTreeMap<&'static str, usize> {
    let mut counts = BTreeMap::new();
    for node in problem.nodes() {
        if node.sort != boolean {
            continue;
        }
        let relation = match node.kind {
            IrKind::Real(RealKind::Compare(RealComparison::Le)) => "<=",
            IrKind::Real(RealKind::Compare(RealComparison::Lt)) => "<",
            IrKind::Real(RealKind::Compare(RealComparison::Ge)) => ">=",
            IrKind::Real(RealKind::Compare(RealComparison::Gt)) => ">",
            IrKind::Ground(Ground::Equal) => "=",
            IrKind::Ground(Ground::Distinct) => "distinct",
            _ => "bool",
        };
        *counts.entry(relation).or_default() += 1;
    }
    counts
}

fn status(error: &PipeFailure) -> &'static str {
    match error {
        PipeFailure::Lowering(Failure::Refused(_)) => "REFUSED_BY_LOWERING",
        PipeFailure::Preparation { .. } => "REFUSED_BY_READER",
        PipeFailure::NotAdmittedToday(_) => "REFUSED_BY_FREEZE",
        PipeFailure::PushPop
        | PipeFailure::Logic(_)
        | PipeFailure::UnknownCommand(_)
        | PipeFailure::UnknownSort(_)
        | PipeFailure::BadArgument => "REFUSED_BY_COMMAND",
        PipeFailure::Stopped(_)
        | PipeFailure::Incomplete { .. }
        | PipeFailure::Lowering(Failure::Stopped(_))
        | PipeFailure::Lowering(Failure::Incomplete { .. }) => "STOPPED",
        _ => "DEFECT",
    }
}

/// The typed refusal named: symbol or sort names resolved from the environment
/// where the refusal carries an id.
fn named(error: &PipeFailure, parsed: Option<&Parsed>) -> String {
    match error {
        PipeFailure::Lowering(Failure::Refused(Refusal::UninterpretedFunction(id))) => parsed
            .map(|parsed| {
                format!(
                    "UninterpretedFunction({})",
                    parsed.environment.symbols[*id].name
                )
            })
            .unwrap_or_else(|| "UninterpretedFunction".to_string()),
        PipeFailure::Lowering(Failure::Refused(Refusal::ConstantAtDeclaredSort(id))) => parsed
            .map(|parsed| format!("ConstantAtDeclaredSort({})", parsed.environment.sorts[*id]))
            .unwrap_or_else(|| "ConstantAtDeclaredSort".to_string()),
        PipeFailure::Lowering(Failure::Refused(Refusal::DefinedFunctionAtDeclaredSort(id))) => {
            parsed
                .map(|parsed| {
                    format!(
                        "DefinedFunctionAtDeclaredSort({})",
                        parsed.environment.definitions[*id].name
                    )
                })
                .unwrap_or_else(|| "DefinedFunctionAtDeclaredSort".to_string())
        }
        PipeFailure::Lowering(Failure::Refused(Refusal::EqualityAtDeclaredSort(id))) => parsed
            .map(|parsed| format!("EqualityAtDeclaredSort({})", parsed.environment.sorts[*id]))
            .unwrap_or_else(|| "EqualityAtDeclaredSort".to_string()),
        PipeFailure::Lowering(Failure::Refused(Refusal::DistinctAtDeclaredSort(id))) => parsed
            .map(|parsed| format!("DistinctAtDeclaredSort({})", parsed.environment.sorts[*id]))
            .unwrap_or_else(|| "DistinctAtDeclaredSort".to_string()),
        PipeFailure::Lowering(Failure::Refused(Refusal::IteAtDeclaredSort(id))) => parsed
            .map(|parsed| format!("IteAtDeclaredSort({})", parsed.environment.sorts[*id]))
            .unwrap_or_else(|| "IteAtDeclaredSort".to_string()),
        other => format!("{other:?}"),
    }
}

fn form_of(error: &PipeFailure) -> String {
    match error {
        PipeFailure::Preparation { form, .. } => {
            let truncated: String = form.chars().take(300).collect();
            truncated
        }
        _ => String::new(),
    }
}

/// Whole-library driver: one list of files, one TSV of rows, resumable.
#[test]
#[ignore]
fn whole_files() {
    use std::io::Write;
    let list = std::env::var("REAL_LOWER_PATHS").expect("path list");
    let output_path = std::env::var("REAL_LOWER_OUTPUT").expect("output path");
    let node_budget = std::env::var("REAL_LOWER_NODE_BUDGET")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(usize::MAX);
    let seconds = std::env::var("REAL_LOWER_SECONDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(300);
    let breakage = std::env::var("REAL_LOWER_BREAK");
    let planted = match breakage.as_deref() {
        Ok("chain") => Breakage::ChainAsFirstPair,
        Ok("minus") => Breakage::RightNestedMinus,
        Ok("gt") => Breakage::GtAsGe,
        Ok("scale") => Breakage::InvertedScale,
        _ => Breakage::Faithful,
    };
    let mut previous = std::fs::read_to_string(&output_path).unwrap_or_default();
    if !previous.is_empty() && !previous.ends_with('\n') {
        let complete = previous.rfind('\n').map_or(0, |index| index + 1);
        previous.truncate(complete);
        std::fs::OpenOptions::new()
            .write(true)
            .open(&output_path)
            .unwrap()
            .set_len(u64::try_from(complete).unwrap())
            .unwrap();
    }
    let done: std::collections::HashSet<String> = previous
        .lines()
        .filter(|line| line.split('\t').count() == 4)
        .filter_map(|line| line.split_once('\t').map(|(path, _)| path.to_owned()))
        .collect();
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&output_path)
        .unwrap();
    for path in std::fs::read_to_string(&list).unwrap().lines() {
        if path.trim().is_empty() || done.contains(path) {
            continue;
        }
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            ..CheckLimits::default()
        });
        let mut file = std::fs::File::open(path).unwrap();
        let (state, detail, form) = match read(&mut file, &control) {
            Ok(parsed) => match run(&parsed, &control, node_budget, planted) {
                Ok((context, _arena, _lowered, problem)) => {
                    let atoms = atoms_by_relation(&problem, context.bool_sort())
                        .iter()
                        .map(|(relation, count)| format!("{relation}:{count}"))
                        .collect::<Vec<_>>()
                        .join(",");
                    (
                        "LOWERED".to_string(),
                        format!("nodes={} atoms={}", problem.nodes().len(), atoms),
                        String::new(),
                    )
                }
                Err(error) => (
                    status(&error).to_string(),
                    named(&error, Some(&parsed)),
                    form_of(&error),
                ),
            },
            Err(error) => (
                status(&error).to_string(),
                named(&error, None),
                form_of(&error),
            ),
        };
        let (detail, form) = (
            detail.replace(['\n', '\t'], " "),
            form.replace(['\n', '\t'], " "),
        );
        writeln!(output, "{path}\t{state}\t{detail}\t{form}").unwrap();
        output.flush().unwrap();
    }
}

#[test]
fn a_small_file_goes_through_the_pipe() {
    let script = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const b Bool)(define-fun max ((p Real) (q Real)) Real (ite (< p q) q p))(assert (let ((w (max x y))) (and (> w 0) (<= (- w x) 1.5) (= b (or (distinct x y) false)))))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let parsed = read(&mut script.as_bytes(), &control).unwrap();
    let (context, _arena, lowered, problem) =
        run(&parsed, &control, usize::MAX, Breakage::Faithful).unwrap();
    assert_eq!(lowered.variables.len(), 3);
    assert!(problem
        .nodes()
        .iter()
        .any(|node| node.sort == context.bool_sort()));
    let atoms = atoms_by_relation(&problem, context.bool_sort());
    assert!(atoms.get(">").copied().is_some());
    assert!(atoms.get("<=").copied().is_some());
}

#[test]
fn push_and_pop_are_command_refusals() {
    let script = "(set-logic QF_LRA)(push 1)(declare-const x Real)";
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        read(&mut script.as_bytes(), &control),
        Err(PipeFailure::PushPop)
    ));
}

#[test]
fn a_declared_sort_refusal_is_named() {
    let script = "(set-logic QF_UFLRA)(declare-sort S1 0)(declare-fun f1 () S1)(declare-fun f2 () S1)(assert (not (= f1 f2)))";
    let control = CheckControl::new(&CheckLimits::default());
    let parsed = read(&mut script.as_bytes(), &control).unwrap();
    let error = match run(&parsed, &control, usize::MAX, Breakage::Faithful) {
        Ok(_) => panic!("expected a refusal"),
        Err(error) => error,
    };
    assert!(
        matches!(
            error,
            PipeFailure::Lowering(Failure::Refused(Refusal::EqualityAtDeclaredSort(0)))
        ),
        "{error:?}"
    );
    assert_eq!(named(&error, Some(&parsed)), "EqualityAtDeclaredSort(S1)");
}

#[test]
fn a_nonlinear_reader_refusal_names_the_form() {
    let script = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(assert (* x y))";
    let control = CheckControl::new(&CheckLimits::default());
    let parsed = read(&mut script.as_bytes(), &control).unwrap();
    let error = match run(&parsed, &control, usize::MAX, Breakage::Faithful) {
        Ok(_) => panic!("expected a refusal"),
        Err(error) => error,
    };
    match error {
        PipeFailure::Preparation { error, form } => {
            assert!(form.contains("(* x y)"), "{form}");
            let kind = &error.kind;
            assert!(matches!(
                kind,
                super::super::RealSyntaxErrorKind::NotLinearProduct { .. }
            ));
        }
        other => panic!("expected a reader refusal, got {other:?}"),
    }
}

/// The `breakage` switch: each planted breakage is visible in the frozen
/// problem.
#[test]
fn each_planted_breakage_changes_the_problem() {
    type Visible = fn(&RealProblem, EngineSort) -> bool;
    let scripts: Vec<(&str, Breakage, Visible)> = vec![
        (
            "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (> x y z))",
            Breakage::ChainAsFirstPair,
            |problem, boolean| {
                // the faithful chain freezes two gt atoms and one and; the
                // breakage keeps one gt atom and no and
                problem
                    .nodes()
                    .iter()
                    .filter(|node| node.sort == boolean)
                    .count()
                    == 1
            },
        ),
        (
            "(set-logic QF_LRA)(declare-const a Real)(declare-const b Real)(declare-const c Real)(assert (< (- a b c) a))",
            Breakage::RightNestedMinus,
            |problem, _boolean| {
                // faithful left fold: Subtract(Subtract(a,b),c) — the minus's
                // second argument is the variable c; right-nested:
                // Subtract(a, Subtract(b,c)) — a subtract
                let nodes = problem.nodes();
                let root = nodes
                    .iter()
                    .find(|node| node.id == problem.roots()[0].node)
                    .expect("the root is frozen");
                let minus = nodes
                    .iter()
                    .find(|node| node.id == root.arguments[0])
                    .expect("the minus is frozen");
                let second = nodes
                    .iter()
                    .find(|node| node.id == minus.arguments[1])
                    .expect("the second argument is frozen");
                matches!(second.kind, IrKind::Real(RealKind::Subtract))
            },
        ),
        (
            "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)(assert (> x y))",
            Breakage::GtAsGe,
            |problem, _boolean| {
                problem.nodes().iter().any(|node| {
                    matches!(
                        node.kind,
                        IrKind::Real(RealKind::Compare(RealComparison::Ge))
                    )
                })
            },
        ),
        (
            "(set-logic QF_LRA)(declare-const x Real)(assert (/ x 2))",
            Breakage::InvertedScale,
            |problem, _boolean| {
                problem.nodes().iter().any(|node| {
                    node.factor
                        .as_ref()
                        .is_some_and(|factor| {
                            factor == &crate::exact::ExactRational::from_integer(
                                crate::exact::ExactInteger::from(2),
                            )
                        })
                })
            },
        ),
    ];
    for (script, breakage, broken) in scripts {
        let control = CheckControl::new(&CheckLimits::default());
        let parsed = read(&mut script.as_bytes(), &control).unwrap();
        let faithful = run(&parsed, &control, usize::MAX, Breakage::Faithful).unwrap();
        let broken_problem = run(&parsed, &control, usize::MAX, breakage).unwrap();
        assert!(
            !broken(&faithful.3, faithful.0.bool_sort()),
            "{breakage:?} visible in the faithful problem"
        );
        assert!(
            broken(&broken_problem.3, broken_problem.0.bool_sort()),
            "{breakage:?} not visible in the broken problem"
        );
    }
}
