use super::model::*;
use super::prepare::error;
use crate::check_control::CheckControl;
#[cfg(test)]
use crate::query::CheckLimits;
use crate::reader::{FormReader, Items, Node, NodeKind, ReadOutcome, TokenKind};
use std::fs::File;
use std::io::Read;
#[cfg(test)]
use std::io::Write;
use std::sync::Arc;

pub(crate) enum FileFailure<E = std::convert::Infallible> {
    Preparation(RealSyntaxOutcome),
    Reader(crate::reader::ReadError),
    Consumer(E),
}
impl<E> From<RealSyntaxOutcome> for FileFailure<E> {
    fn from(outcome: RealSyntaxOutcome) -> Self {
        Self::Preparation(outcome)
    }
}
pub(crate) struct FileResult {
    pub(crate) assertions: usize,
    queries: usize,
    pub(crate) nodes: usize,
    pub(crate) status: Option<String>,
    pub(crate) result: Result<(), FileFailure>,
}
fn atom(node: Node<'_>) -> Result<&str, RealSyntaxOutcome> {
    match node.kind() {
        NodeKind::Atom(t)
            if matches!(
                t.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Ok(t.text())
        }
        _ => Err(error(
            node,
            RealSyntaxErrorKind::MalformedDeclaration {
                name: Arc::from("identifier"),
            },
        )),
    }
}
fn list(node: Node<'_>) -> Result<Items<'_>, RealSyntaxOutcome> {
    match node.kind() {
        NodeKind::List(items) => Ok(items),
        _ => Err(error(
            node,
            RealSyntaxErrorKind::MalformedDeclaration {
                name: Arc::from("list"),
            },
        )),
    }
}
fn arity(form: Node<'_>, actual: usize, expected: usize) -> Result<(), RealSyntaxOutcome> {
    if actual != expected {
        return Err(error(
            form,
            RealSyntaxErrorKind::Arity {
                expected_min: expected,
                expected_max: Some(expected),
                actual,
            },
        ));
    }
    Ok(())
}
fn fresh(
    name: &str,
    at: Node<'_>,
    env: &RealSyntaxEnvironment,
    sort_namespace: bool,
) -> Result<(), RealSyntaxOutcome> {
    let duplicate = if sort_namespace {
        env.sort_by_name.contains_key(name)
    } else {
        env.symbol_by_name.contains_key(name) || env.definition_by_name.contains_key(name)
    };
    if duplicate
        || if sort_namespace {
            matches!(name, "Int" | "Bool" | "Real")
        } else {
            super::heads::admitted(name, env).is_some()
        }
    {
        return Err(error(
            at,
            RealSyntaxErrorKind::DuplicateDeclaration {
                namespace: if sort_namespace { "sort" } else { "function" },
                name: Arc::from(name),
            },
        ));
    }
    Ok(())
}

fn command_prepared(
    form: Node<'_>,
    env: &mut RealSyntaxEnvironment,
    defs: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
    stats: &mut FileResult,
) -> Result<PreparedEvent, RealSyntaxOutcome> {
    control.poll().map_err(RealSyntaxOutcome::Stopped)?;
    let items = list(form)?;
    if items.is_empty() {
        return Err(error(
            form,
            RealSyntaxErrorKind::UnsupportedCommand {
                name: Arc::from("empty"),
            },
        ));
    }
    let name = atom(items.get(0))?;
    let mut event = PreparedEvent::Metadata;
    match name {
        "set-logic" => {
            arity(form, items.len(), 2)?;
            let logic = atom(items.get(1))?;
            let expected = match env.logic {
                RealSyntaxLogic::QfNia => "QF_NIA",
                RealSyntaxLogic::QfNra => "QF_NRA",
                RealSyntaxLogic::QfLia => "QF_LIA",
                RealSyntaxLogic::QfIdl => "QF_IDL",
                RealSyntaxLogic::QfUflia => "QF_UFLIA",
                RealSyntaxLogic::QfUfidl => "QF_UFIDL",
                RealSyntaxLogic::QfLra => "QF_LRA",
                RealSyntaxLogic::QfRdl => "QF_RDL",
                RealSyntaxLogic::QfUflra => "QF_UFLRA",
            };
            if logic != expected {
                return Err(error(
                    items.get(1),
                    RealSyntaxErrorKind::OutsideLogic {
                        name: Arc::from(logic),
                    },
                ));
            }
        }
        "set-info" | "set-option" => {
            let unused_info = name == "set-info"
                && items.len() == 2
                && !matches!(items.get(1).kind(), NodeKind::Atom(t) if t.text() == ":status");
            if items.len() < 3 && !unused_info {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::UnsupportedCommand {
                        name: Arc::from(name),
                    },
                ));
            }
            if name == "set-option"
                && matches!(items.get(1).kind(), NodeKind::Atom(t) if t.text() == ":incremental")
                && !matches!(items.get(2).kind(), NodeKind::Atom(t) if t.text() == "false")
            {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::UnsupportedCommand {
                        name: Arc::from("incremental-mode"),
                    },
                ));
            }
            if name == "set-info"
                && matches!(items.get(1).kind(), NodeKind::Atom(t) if t.text() == ":status")
            {
                stats.status = Some(atom(items.get(2))?.to_string());
            }
        }
        "declare-sort" => {
            arity(form, items.len(), 3)?;
            let sort_name = atom(items.get(1))?;
            fresh(sort_name, items.get(1), env, true)?;
            if !env.logic.has_uf() {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::OutsideLogic {
                        name: Arc::from("declare-sort"),
                    },
                ));
            }
            if !matches!(items.get(2).kind(), NodeKind::Atom(t) if t.kind() == TokenKind::Numeral && t.text() == "0")
            {
                return Err(error(
                    items.get(2),
                    RealSyntaxErrorKind::MalformedDeclaration {
                        name: Arc::from(sort_name),
                    },
                ));
            }
            env.add_sort(Arc::from(sort_name));
        }
        "declare-fun" | "declare-const" => {
            if items.len() != if name == "declare-fun" { 4 } else { 3 } {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::MalformedDeclaration {
                        name: Arc::from(name),
                    },
                ));
            }
            let function = atom(items.get(1))?;
            fresh(function, items.get(1), env, false)?;
            let mut args = Vec::new();
            if name == "declare-fun" {
                for arg in list(items.get(2))?.iter() {
                    args.push(command_sort(arg, env)?);
                }
            }
            if !args.is_empty() && !env.logic.has_uf() {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::OutsideLogic {
                        name: Arc::from("declare-fun"),
                    },
                ));
            }
            let result = command_sort(items.get(items.len() - 1), env)?;
            env.add_symbol(Arc::from(function), args, result);
        }
        "define-fun" => {
            if items.len() != 5 {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::MalformedDefinition {
                        name: Arc::from(name),
                    },
                ));
            }
            let function = atom(items.get(1))?;
            fresh(function, items.get(1), env, false)?;
            let mut params = Vec::new();
            for parameter in list(items.get(2))
                .map_err(|_| {
                    error(
                        items.get(2),
                        RealSyntaxErrorKind::MalformedDefinition {
                            name: Arc::from(function),
                        },
                    )
                })?
                .iter()
            {
                let pair = list(parameter).map_err(|_| {
                    error(
                        parameter,
                        RealSyntaxErrorKind::MalformedDefinition {
                            name: Arc::from(function),
                        },
                    )
                })?;
                if pair.len() != 2 {
                    return Err(error(
                        parameter,
                        RealSyntaxErrorKind::MalformedDefinition {
                            name: Arc::from(function),
                        },
                    ));
                }
                params.push((
                    Arc::from(atom(pair.get(0))?),
                    command_sort(pair.get(1), env)?,
                ));
            }
            let result = command_sort(items.get(3), env)?;
            env.add_definition(Arc::from(function), params, result, items.get(4).to_sexpr());
            append_definition(env, defs, control, budget)?;
            event = PreparedEvent::Definition {
                id: env.definitions.len() - 1,
            };
            register_names(items.get(4), env, defs, control, budget)?;
        }
        "assert" => {
            arity(form, items.len(), 2)?;
            let body = items.get(1);
            let graph = match prepare_assertion(body, env, defs, control, budget) {
                RealSyntaxOutcome::Prepared(graph) => graph,
                outcome => return Err(outcome),
            };
            if graph.nodes[graph.root].sort() != RealSyntaxSort::Boolean {
                return Err(error(
                    body,
                    RealSyntaxErrorKind::SortMismatch {
                        expected: RealSyntaxSort::Boolean,
                        found: graph.nodes[graph.root].sort(),
                    },
                ));
            }
            stats.assertions += 1;
            stats.nodes += graph.nodes.len();
            register_names(body, env, defs, control, budget)?;
            event = PreparedEvent::Assertion {
                ordinal: stats.assertions - 1,
                graph,
            };
        }
        "check-sat" => {
            arity(form, items.len(), 1)?;
            if stats.queries != 0 {
                return Err(error(
                    form,
                    RealSyntaxErrorKind::UnsupportedCommand {
                        name: Arc::from("multiple-check-sat"),
                    },
                ));
            }
            stats.queries += 1;
            event = PreparedEvent::CheckSat {
                assertions: stats.assertions,
            };
        }
        "exit" | "get-model" | "get-proof" | "get-unsat-core" => arity(form, items.len(), 1)?,
        "get-info" | "get-option" | "get-value" => arity(form, items.len(), 2)?,
        _ => {
            return Err(error(
                form,
                RealSyntaxErrorKind::UnsupportedCommand {
                    name: Arc::from(name),
                },
            ))
        }
    }
    Ok(event)
}

pub(super) fn read_file(
    path: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    budget: usize,
) -> FileResult {
    let mut stats = FileResult {
        assertions: 0,
        queries: 0,
        nodes: 0,
        status: None,
        result: Ok(()),
    };
    let mut env = RealSyntaxEnvironment::new(logic);
    let mut defs = DefinitionSet::default();
    let mut reader = FormReader::new(path);
    let mut file = File::open(path).expect("input file");
    let mut buffer = [0u8; 65536];
    let mut finished = false;
    stats.result = (|| {
        loop {
            control.poll().map_err(RealSyntaxOutcome::Stopped)?;
            match reader.advance().map_err(FileFailure::Reader)? {
                ReadOutcome::Item(()) => command(
                    reader.form().expect("completed form"),
                    &mut env,
                    &mut defs,
                    control,
                    budget,
                    &mut stats,
                )?,
                ReadOutcome::Eof => break,
                ReadOutcome::NeedMore => {
                    assert!(!finished, "reader must finish");
                    let n = file.read(&mut buffer).expect("read file");
                    if n == 0 {
                        reader.finish();
                        finished = true;
                    } else {
                        reader.feed(&buffer[..n]).map_err(FileFailure::Reader)?;
                    }
                }
            }
        }
        stats.nodes += defs.graph.nodes.len();
        Ok(())
    })();
    stats
}

pub(super) fn quote_json(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
pub(super) fn kind_name(kind: &RealSyntaxErrorKind) -> &'static str {
    match kind {
        RealSyntaxErrorKind::UnknownSymbol => "UnknownSymbol",
        RealSyntaxErrorKind::Arity { .. } => "Arity",
        RealSyntaxErrorKind::SortMismatch { .. } => "SortMismatch",
        RealSyntaxErrorKind::NotLinearProduct { .. } => "NotLinearProduct",
        RealSyntaxErrorKind::NotLinearDivisor => "NotLinearDivisor",
        RealSyntaxErrorKind::ZeroDivisor => "ZeroDivisor",
        RealSyntaxErrorKind::OutsideLogic { .. } => "OutsideLogic",
        RealSyntaxErrorKind::MalformedLiteral => "MalformedLiteral",
        RealSyntaxErrorKind::MalformedLet => "MalformedLet",
        RealSyntaxErrorKind::MalformedQuantifier => "MalformedQuantifier",
        RealSyntaxErrorKind::NonSymbolHead => "NonSymbolHead",
        RealSyntaxErrorKind::MalformedAnnotation => "MalformedAnnotation",
        RealSyntaxErrorKind::DuplicateBinder { .. } => "DuplicateBinder",
        RealSyntaxErrorKind::UnknownSort { .. } => "UnknownSort",
        RealSyntaxErrorKind::MalformedDeclaration { .. } => "MalformedDeclaration",
        RealSyntaxErrorKind::DuplicateDeclaration { .. } => "DuplicateDeclaration",
        RealSyntaxErrorKind::MalformedDefinition { .. } => "MalformedDefinition",
        RealSyntaxErrorKind::InvalidIndex { .. } => "InvalidIndex",
        RealSyntaxErrorKind::NotDifferenceLogic { .. } => "NotDifferenceLogic",
        RealSyntaxErrorKind::UnsupportedCommand { .. } => "UnsupportedCommand",
    }
}
fn row(path: &str, stats: &FileResult) -> String {
    let prefix = format!(
        "{{\"file\":{},\"assertions\":{},\"nodes\":{},\"declared_status\":{}",
        quote_json(path),
        stats.assertions,
        stats.nodes,
        stats
            .status
            .as_deref()
            .map(quote_json)
            .unwrap_or("null".into())
    );
    let detail = match &stats.result {
        Ok(()) => "\"outcome\":\"read\"".into(),
        Err(FileFailure::Preparation(RealSyntaxOutcome::Error(e))) => format!(
            "\"outcome\":\"refused\",\"form\":{},\"detail\":{},\"span\":[{},{}]",
            quote_json(kind_name(&e.kind)),
            quote_json(&format!("{:?}", e.kind)),
            e.span.start,
            e.span.end
        ),
        Err(FileFailure::Preparation(RealSyntaxOutcome::Stopped(reason))) => format!(
            "\"outcome\":\"stopped\",\"reason\":{},\"bound\":null",
            quote_json(&format!("{reason:?}"))
        ),
        Err(FileFailure::Preparation(RealSyntaxOutcome::Incomplete { bound })) => {
            format!("\"outcome\":\"stopped\",\"reason\":\"node-budget\",\"bound\":{bound}")
        }
        Err(FileFailure::Reader(e)) => format!(
            "\"outcome\":\"refused\",\"form\":{},\"detail\":{},\"span\":[{},{}]",
            quote_json(&format!("Reader::{:?}", e.kind)),
            quote_json(&format!("{:?}", e.kind)),
            e.span.start,
            e.span.end
        ),
        _ => unreachable!(),
    };
    format!("{prefix},{detail}}}\n")
}

#[test]
#[ignore = "whole-file evidence driver; input selected by environment"]
fn integer_file_evidence() {
    let path = std::env::var("ARITHMETIC_FILE").expect("ARITHMETIC_FILE");
    let output = std::env::var("ARITHMETIC_ROW").expect("ARITHMETIC_ROW");
    let logic = match std::env::var("ARITHMETIC_LOGIC").unwrap().as_str() {
        "QF_LIA" => RealSyntaxLogic::QfLia,
        "QF_IDL" => RealSyntaxLogic::QfIdl,
        "QF_UFLIA" => RealSyntaxLogic::QfUflia,
        "QF_UFIDL" => RealSyntaxLogic::QfUfidl,
        _ => panic!("integer logic"),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let stats = read_file(&path, logic, &control, usize::MAX);
    File::create(output)
        .unwrap()
        .write_all(row(&path, &stats).as_bytes())
        .unwrap();
}

pub(super) fn read_commands(
    text: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    budget: usize,
) -> FileResult {
    let mut stats = FileResult {
        assertions: 0,
        queries: 0,
        nodes: 0,
        status: None,
        result: Ok(()),
    };
    let mut env = RealSyntaxEnvironment::new(logic);
    let mut defs = DefinitionSet::default();
    let mut reader = FormReader::new("commands.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    stats.result = (|| {
        loop {
            control.poll().map_err(RealSyntaxOutcome::Stopped)?;
            match reader.next_form().map_err(FileFailure::Reader)? {
                ReadOutcome::Item(form) => {
                    command(form, &mut env, &mut defs, control, budget, &mut stats)?
                }
                ReadOutcome::Eof => break,
                ReadOutcome::NeedMore => unreachable!(),
            }
        }
        Ok(())
    })();
    stats
}

pub(super) struct CommandValidator {
    env: RealSyntaxEnvironment,
    defs: DefinitionSet,
    stats: FileResult,
    pub(super) commands: usize,
    strict_uf: bool,
}

impl CommandValidator {
    pub(super) fn new(logic: RealSyntaxLogic) -> Self {
        let mut env = RealSyntaxEnvironment::new(logic);
        env.validation_only = true;
        Self {
            env,
            defs: DefinitionSet::default(),
            stats: FileResult {
                assertions: 0,
                queries: 0,
                nodes: 0,
                status: None,
                result: Ok(()),
            },
            commands: 0,
            strict_uf: false,
        }
    }

    pub(super) fn quantified_uf(logic: RealSyntaxLogic) -> Self {
        let mut validator = Self::new(logic);
        validator.strict_uf = true;
        validator.env.quantified_annotations = true;
        validator
    }

    pub(super) fn read(&mut self, form: Node<'_>, control: &CheckControl) -> Result<(), String> {
        let result = command_prepared(
            form,
            &mut self.env,
            &mut self.defs,
            control,
            usize::MAX,
            &mut self.stats,
        );
        match result {
            Ok(event) => {
                let graph = match &event {
                    PreparedEvent::Assertion { graph, .. } => Some(graph),
                    PreparedEvent::Definition { .. } => Some(&self.defs.graph),
                    _ => None,
                };
                if self.strict_uf
                    && graph.is_some_and(|graph| {
                        graph.nodes.iter().any(|node| {
                            matches!(
                                node,
                                PreparedRealSyntaxNode::Application {
                                    operator: RealSyntaxOperator::IntegerDiv
                                        | RealSyntaxOperator::Mod
                                        | RealSyntaxOperator::Divisible,
                                    ..
                                } | PreparedRealSyntaxNode::IndexedApplication {
                                    operator: RealSyntaxOperator::Divisible,
                                    ..
                                }
                            )
                        })
                    })
                {
                    return Err("unsupported UF arithmetic operator".into());
                }
            }
            Err(RealSyntaxOutcome::Error(error)) => match error.kind {
                RealSyntaxErrorKind::OutsideLogic { .. }
                | RealSyntaxErrorKind::UnsupportedCommand { .. }
                    if self.strict_uf =>
                {
                    return Err(format!(
                        "unsupported UF arithmetic command: {:?}",
                        error.kind
                    ));
                }
                RealSyntaxErrorKind::NotLinearProduct { .. }
                | RealSyntaxErrorKind::NotLinearDivisor
                | RealSyntaxErrorKind::ZeroDivisor
                | RealSyntaxErrorKind::OutsideLogic { .. }
                | RealSyntaxErrorKind::NotDifferenceLogic { .. }
                | RealSyntaxErrorKind::UnsupportedCommand { .. } => {}
                _ => return Err(format!("invalid arithmetic command: {:?}", error.kind)),
            },
            Err(RealSyntaxOutcome::Stopped(_) | RealSyntaxOutcome::Incomplete { .. }) => {
                return Err("arithmetic command validation stopped".into());
            }
            Err(RealSyntaxOutcome::Prepared(_)) => unreachable!(),
        }
        // Later commands need a definition's signature, not its reasoning support or value.
        self.env.discard_definition_bodies();
        if self.strict_uf
            && self.env.symbols.iter().any(|symbol| {
                symbol.arg_sorts.contains(&RealSyntaxSort::Boolean)
                    || std::iter::once(&symbol.result_sort)
                        .chain(&symbol.arg_sorts)
                        .any(|sort| {
                            matches!(sort, RealSyntaxSort::Integer | RealSyntaxSort::Real)
                                && *sort != self.env.logic.numeric_sort()
                        })
            })
        {
            return Err("unsupported UF arithmetic signature".into());
        }
        self.defs = DefinitionSet::default();
        self.commands += 1;
        Ok(())
    }

    pub(super) fn read_text(&mut self, text: &str, control: &CheckControl) -> Result<(), String> {
        let mut reader = FormReader::new("commands.smt2");
        reader
            .feed(text.as_bytes())
            .map_err(|error| format!("{error:?}"))?;
        reader.finish();
        match reader.next_form().map_err(|error| format!("{error:?}"))? {
            ReadOutcome::Item(form) => self.read(form, control),
            _ => Err("missing arithmetic command".into()),
        }
    }
}

fn register_names(
    body: Node<'_>,
    env: &mut RealSyntaxEnvironment,
    defs: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
) -> Result<(), RealSyntaxOutcome> {
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        if super::heads::is_annotation(node) {
            let attrs = super::heads::annotation_attributes(node, env.quantified_annotations)?;
            for pair in attrs.windows(2) {
                if let crate::reader::SExprKind::Atom(key) = &pair[0].kind {
                    if key.text == ":named" {
                        if let crate::reader::SExprKind::Atom(alias) = &pair[1].kind {
                            fresh(&alias.text, node, env, false)?;
                            let NodeKind::List(annotation) = node.kind() else {
                                unreachable!()
                            };
                            let named = annotation.get(1);
                            // Preparing independently verifies that no let-bound variable escapes.
                            let named_graph = match super::definitions::prepare_definition_term(
                                named, env, defs, control, budget,
                            ) {
                                RealSyntaxOutcome::Prepared(graph) => graph,
                                outcome => return Err(outcome),
                            };
                            env.add_definition(
                                Arc::from(alias.text.as_str()),
                                vec![],
                                named_graph.nodes[named_graph.root].sort(),
                                named.to_sexpr(),
                            );
                            append_definition(env, defs, control, budget)?;
                        }
                    }
                }
            }
            if env.quantified_annotations {
                let NodeKind::List(annotation) = node.kind() else {
                    unreachable!()
                };
                pending.push(annotation.get(1));
                continue;
            }
        }
        if let NodeKind::List(children) = node.kind() {
            pending.extend(children.iter());
        }
    }
    Ok(())
}

pub(crate) enum PreparedEvent {
    Definition {
        id: usize,
    },
    Assertion {
        ordinal: usize,
        graph: PreparedRealSyntaxGraph,
    },
    CheckSat {
        assertions: usize,
    },
    Metadata,
}

pub(crate) struct EventResult<E> {
    pub(crate) stats: FileResult,
    pub(crate) environment: RealSyntaxEnvironment,
    pub(crate) definitions: DefinitionSet,
    pub(crate) result: Result<(), FileFailure<E>>,
}

fn command(
    form: Node<'_>,
    env: &mut RealSyntaxEnvironment,
    defs: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
    stats: &mut FileResult,
) -> Result<(), RealSyntaxOutcome> {
    command_prepared(form, env, defs, control, budget, stats).map(|_| ())
}

fn append_definition(
    env: &RealSyntaxEnvironment,
    defs: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
) -> Result<(), RealSyntaxOutcome> {
    if env.logic.is_integer() {
        super::definitions::append_definition(env, defs, control, budget)
    } else {
        match super::prepare::prepare_definitions_only(env, control, budget) {
            RealSyntaxOutcome::Prepared(graph) => {
                defs.graph = graph;
                Ok(())
            }
            outcome => Err(outcome),
        }
    }
}

fn prepare_assertion(
    body: Node<'_>,
    env: &RealSyntaxEnvironment,
    defs: &DefinitionSet,
    control: &CheckControl,
    budget: usize,
) -> RealSyntaxOutcome {
    if env.logic.is_integer() {
        super::definitions::prepare_definition_term(body, env, defs, control, budget)
    } else {
        super::prepare::prepare_term(body, env, control, budget)
    }
}

pub(crate) fn read_events<E>(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    budget: usize,
    mut emit: impl FnMut(PreparedEvent, &RealSyntaxEnvironment, &DefinitionSet) -> Result<(), E>,
) -> EventResult<E> {
    let mut stats = FileResult {
        assertions: 0,
        queries: 0,
        nodes: 0,
        status: None,
        result: Ok(()),
    };
    let mut environment = RealSyntaxEnvironment::new(logic);
    let mut definitions = DefinitionSet::default();
    let mut reader = FormReader::new(source);
    let mut buffer = [0u8; 65536];
    let mut finished = false;
    let result = (|| {
        loop {
            control.poll().map_err(RealSyntaxOutcome::Stopped)?;
            match reader.advance().map_err(FileFailure::Reader)? {
                ReadOutcome::Item(()) => {
                    let event = command_prepared(
                        reader.form().expect("completed form"),
                        &mut environment,
                        &mut definitions,
                        control,
                        budget,
                        &mut stats,
                    )?;
                    emit(event, &environment, &definitions).map_err(FileFailure::Consumer)?;
                }
                ReadOutcome::Eof => break,
                ReadOutcome::NeedMore => {
                    assert!(!finished, "reader must finish");
                    let count = input.read(&mut buffer).expect("read input");
                    if count == 0 {
                        reader.finish();
                        finished = true;
                    } else {
                        reader.feed(&buffer[..count]).map_err(FileFailure::Reader)?;
                    }
                }
            }
        }
        Ok(())
    })();
    stats.nodes += definitions.graph.nodes.len();
    EventResult {
        stats,
        environment,
        definitions,
        result,
    }
}

pub(super) fn command_sort(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
) -> Result<RealSyntaxSort, RealSyntaxOutcome> {
    if !env.logic.is_integer()
        && matches!(form.kind(), NodeKind::Atom(token)
            if token.text() == "Real" && matches!(token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved))
    {
        return Ok(RealSyntaxSort::Real);
    }
    super::heads::sort(form, env)
}
