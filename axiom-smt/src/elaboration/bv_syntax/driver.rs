use std::collections::BTreeMap;
use std::io::{Read, Write};

use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

#[derive(Default, Debug)]
pub(super) struct Census {
    pub(super) assertions: usize,
    pub(super) nodes: usize,
    pub(super) largest_width: u32,
    pub(super) operators: BTreeMap<&'static str, usize>,
}

impl Census {
    fn sort(&mut self, sort: Sort) {
        if let Sort::BitVector(width) = sort {
            self.largest_width = self.largest_width.max(width.get());
        }
    }
    fn graph(&mut self, graph: &Prepared) {
        self.nodes += graph.nodes.len();
        if graph.binding_forms != 0 {
            *self.operators.entry("let").or_default() += graph.binding_forms;
        }
        for node in &graph.nodes {
            self.sort(node.sort);
            match node.kind {
                Kind::Apply { operator, .. } => {
                    *self.operators.entry(operator.name()).or_default() += 1;
                }
                Kind::Boolean(value) => {
                    *self
                        .operators
                        .entry(if value { "true" } else { "false" })
                        .or_default() += 1;
                }
                _ => {}
            }
        }
    }
}

pub(super) fn command(
    form: Node<'_>,
    environment: &mut Environment,
    census: &mut Census,
    control: &CheckControl,
    budget: usize,
) -> Result<Option<Prepared>, Failure> {
    command_for_logic(form, environment, census, control, budget, false)
}

pub(super) fn command_ufbv(
    form: Node<'_>,
    environment: &mut Environment,
    census: &mut Census,
    control: &CheckControl,
    budget: usize,
) -> Result<Option<Prepared>, Failure> {
    command_for_logic(form, environment, census, control, budget, true)
}

fn command_for_logic(
    form: Node<'_>,
    environment: &mut Environment,
    census: &mut Census,
    control: &CheckControl,
    budget: usize,
    allow_functions: bool,
) -> Result<Option<Prepared>, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    let NodeKind::List(items) = form.kind() else {
        return Err(outside(form, spelling(form)).into());
    };
    let Some(head) = items.first() else {
        return Err(outside(form, "()").into());
    };
    let name = match head.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::Reserved | TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(token.text())
        }
        _ => None,
    }
    .ok_or_else(|| outside(head, spelling(head)))?;
    match name {
        "set-logic" => {
            arity(form, name, 2, Some(2), items.len())?;
            let logic = identifier(items.get(1));
            if matches!(logic, Some("QF_ABV" | "QF_AUFBV" | "QF_AX")) {
                return Err(outside(items.get(1), "Array").into());
            }
            let uf_logic = match logic {
                Some("QF_BV") => false,
                Some("QF_UFBV") if allow_functions => true,
                _ => return Err(outside(items.get(1), spelling(items.get(1))).into()),
            };
            environment.uf_logic = Some(uf_logic);
        }
        "set-info" | "set-option" | "check-sat" | "exit" | "get-model" | "get-value"
        | "get-info" | "get-option" | "get-assertions" | "get-proof" | "get-unsat-core"
        | "echo" => {}
        "declare-const" => {
            arity(form, name, 3, Some(3), items.len())?;
            let sort = sort(items.get(2))?;
            environment.declare(items.get(1), sort)?;
            census.sort(sort);
        }
        "declare-fun" => {
            arity(form, name, 4, Some(4), items.len())?;
            let NodeKind::List(args) = items.get(2).kind() else {
                return Err(outside(items.get(2), "declare-fun with arguments").into());
            };
            for argument in args.iter().chain(std::iter::once(items.get(3))) {
                control.poll().map_err(Failure::Stopped)?;
                if spelling(argument) == "Array" {
                    return Err(outside(argument, "Array").into());
                }
            }
            if !(args.is_empty() || allow_functions && environment.uf_logic.unwrap_or(true)) {
                return Err(outside(items.get(2), "declare-fun with arguments").into());
            }
            let mut argument_sorts = Vec::with_capacity(args.len());
            for argument in args.iter() {
                control.poll().map_err(Failure::Stopped)?;
                argument_sorts.push(sort(argument)?);
            }
            let result = sort(items.get(3))?;
            if argument_sorts.is_empty() {
                environment.declare(items.get(1), result)?;
            } else {
                for &sort in &argument_sorts {
                    census.sort(sort);
                }
                environment.declare_function(items.get(1), argument_sorts, result)?;
            }
            census.sort(result);
        }
        "define-fun" => {
            arity(form, name, 5, Some(5), items.len())?;
            let NodeKind::List(params) = items.get(2).kind() else {
                return Err(outside(items.get(2), "define-fun parameters").into());
            };
            let mut parameters = Vec::new();
            let mut seen = HashSet::new();
            for param in params.iter() {
                control.poll().map_err(Failure::Stopped)?;
                let NodeKind::List(pair) = param.kind() else {
                    return Err(outside(param, "define-fun parameter").into());
                };
                arity(param, "define-fun parameter", 2, Some(2), pair.len())?;
                let name = binder(pair.get(0))?;
                if !seen.insert(name) {
                    return Err(error(pair.get(0), ErrorKind::DuplicateBinding(name.into())).into());
                }
                parameters.push((name.into(), sort(pair.get(1))?));
            }
            let result = sort(items.get(3))?;
            let definition = prepare_definition(
                items.get(4),
                environment,
                parameters,
                result,
                control,
                budget,
            )?;
            environment.define(items.get(1), definition)?;
            let definition = environment.definitions.last().expect("inserted definition");
            census.graph(&definition.body);
            census.sort(result);
        }
        "assert" => {
            arity(form, name, 2, Some(2), items.len())?;
            let graph = prepare(items.get(1), environment, control, budget)?;
            operator::expect_sort(ExpectedSort::Bool, graph.nodes[graph.root].sort)
                .map_err(|kind| error(items.get(1), kind))?;
            census.graph(&graph);
            census.assertions += 1;
            return Ok(Some(graph));
        }
        _ => return Err(outside(head, name).into()),
    }
    Ok(None)
}

fn file(path: &str, census: &mut Census, budget: usize) -> Result<(), String> {
    let mut input = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut reader = FormReader::new(path);
    let mut environment = Environment::default();
    let control = CheckControl::new(&CheckLimits::default());
    let mut buffer = vec![0; 64 * 1024];
    loop {
        match reader.next_form().map_err(|e| format!("READER {e:?}"))? {
            ReadOutcome::Item(form) => {
                command(form, &mut environment, census, &control, budget)
                    .map_err(|e| format!("{e:?}"))?;
            }
            ReadOutcome::Eof => return Ok(()),
            ReadOutcome::NeedMore => {
                let n = input.read(&mut buffer).map_err(|e| e.to_string())?;
                if n == 0 {
                    reader.finish();
                } else {
                    reader
                        .feed(&buffer[..n])
                        .map_err(|e| format!("READER {e:?}"))?;
                }
            }
        }
    }
}

#[test]
#[ignore]
fn whole_file_sample() {
    let list = std::env::var("BV_TEXT_PATHS").expect("path list");
    let output = std::env::var("BV_TEXT_OUTPUT").expect("output path");
    let budget = std::env::var("BV_TEXT_NODE_BUDGET")
        .ok()
        .map(|s| s.parse().unwrap())
        .unwrap_or(usize::MAX);
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(output)
        .unwrap();
    for path in std::fs::read_to_string(list).unwrap().lines() {
        let mut census = Census::default();
        let result = file(path, &mut census, budget);
        let (status, detail) = match result {
            Ok(()) => ("READ", String::new()),
            Err(reason) => ("REFUSED", reason.replace(['\t', '\n'], " ")),
        };
        let operators = census
            .operators
            .iter()
            .map(|(op, n)| format!("{op}:{n}"))
            .collect::<Vec<_>>()
            .join(";");
        writeln!(
            output,
            "{path}\t{status}\t{}\t{}\t{}\t{operators}\t{detail}",
            census.assertions, census.nodes, census.largest_width
        )
        .unwrap();
        output.flush().unwrap();
    }
}

#[test]
#[ignore]
fn print_sample() {
    let input = std::env::var("BV_TEXT_TERMS").expect("input path");
    let output = std::env::var("BV_TEXT_PRINTED").expect("output path");
    let control = CheckControl::new(&CheckLimits::default());
    let mut output = std::fs::File::create(output).unwrap();
    for line in std::fs::read_to_string(input).unwrap().lines() {
        let (prefix, text) = line.split_once('\t').unwrap();
        let mut reader = FormReader::new("term.smt2");
        reader.feed(prefix.as_bytes()).unwrap();
        reader.finish();
        let mut environment = Environment::default();
        let mut census = Census::default();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            command(form, &mut environment, &mut census, &control, usize::MAX).unwrap();
        }
        let mut reader = FormReader::new("term.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("term");
        };
        match prepare(form, &environment, &control, usize::MAX) {
            Ok(graph) => writeln!(
                output,
                "OK\t{:?}\t{}",
                graph.nodes[graph.root].sort,
                super::printer::print(&graph, &environment, &control, usize::MAX).unwrap()
            )
            .unwrap(),
            Err(error) => writeln!(output, "ERROR\t{error:?}").unwrap(),
        }
    }
}
