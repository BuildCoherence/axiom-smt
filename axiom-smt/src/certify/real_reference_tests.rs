//! The reference table: every row is an SMT-LIB formula, a valuation, and
//! an expected truth value computed by an independent Python evaluator and
//! confirmed by two solvers. The reader below turns the formula column into
//! the node table and the model column into the candidate, and the test
//! recomputes every row with the exact evaluator.

use super::*;
use crate::query::CheckLimits;
use std::collections::HashMap;
use std::path::PathBuf;

#[derive(Debug, PartialEq)]
struct ReferenceRow {
    formula: String,
    model: String,
    expected: bool,
}

#[derive(Debug)]
struct ReferenceTable {
    row_count: usize,
    reals: Vec<String>,
    bools: Vec<String>,
    members: Vec<String>,
    functions: Vec<(String, Vec<RealSort>, RealSort)>,
    rows: Vec<ReferenceRow>,
}

#[derive(Debug)]
struct ParseError(String);

impl std::fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

fn fixture_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("real")
        .join("vectors.tsv")
}

fn parse_sort(token: &str, declared_seen: bool) -> Result<RealSort, ParseError> {
    match token {
        "R" => Ok(RealSort::Real),
        "B" => Ok(RealSort::Boolean),
        "U" if declared_seen => Ok(RealSort::Declared(RealSortId(0))),
        other => Err(ParseError(format!("unknown sort {other}"))),
    }
}

fn parse_header(
    line: &str,
    table: &mut ReferenceTable,
    declared_seen: &mut bool,
) -> Result<(), ParseError> {
    let (key, value) = line
        .split_once(':')
        .ok_or_else(|| ParseError(format!("header field {line}")))?;
    let key = key.trim();
    let value = value.trim();
    match key {
        "format" if value == "real-eval-vectors v1" => {}
        "rows" => {
            table.row_count = value.parse().map_err(|_| ParseError("row count".into()))?;
        }
        "columns" if value == "formula model expected cvc5 z3" => {}
        "reals" => table.reals = value.split_whitespace().map(ToString::to_string).collect(),
        "bool" => table.bools = value.split_whitespace().map(ToString::to_string).collect(),
        "sort" if value == "U" => *declared_seen = true,
        "members" => table.members = value.split_whitespace().map(ToString::to_string).collect(),
        "func" => {
            let (signature, result) = value
                .split_once(" -> ")
                .ok_or_else(|| ParseError(format!("function signature {value}")))?;
            let parts: Vec<&str> = signature.split_whitespace().collect();
            if parts.len() < 2 {
                return Err(ParseError(format!("function signature {value}")));
            }
            let name = parts[0].to_string();
            let argument_sorts = parts[1..]
                .iter()
                .map(|sort| parse_sort(sort, *declared_seen))
                .collect::<Result<_, _>>()?;
            let result_sort = parse_sort(result, *declared_seen)?;
            table.functions.push((name, argument_sorts, result_sort));
        }
        "tool_sha256" | "cvc5_sha256" | "cvc5_version" | "cvc5_flags" | "z3_sha256"
        | "z3_version" | "z3_flags" | "semantics" => {}
        _ => return Err(ParseError(format!("bad header key {key}"))),
    }
    Ok(())
}

fn parse_table(text: &str) -> Result<ReferenceTable, ParseError> {
    let mut table = ReferenceTable {
        row_count: 0,
        reals: Vec::new(),
        bools: Vec::new(),
        members: Vec::new(),
        functions: Vec::new(),
        rows: Vec::new(),
    };
    let mut declared_seen = false;
    let mut seen_columns = false;
    for (number, line) in text.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        if let Some(body) = line.strip_prefix('#') {
            parse_header(body, &mut table, &mut declared_seen)?;
            continue;
        }
        if !seen_columns {
            seen_columns = true;
            continue; // the column header row
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 5 {
            return Err(ParseError(format!(
                "line {number}: expected 5 fields, found {}",
                fields.len()
            )));
        }
        let expected = match fields[2] {
            "true" => true,
            "false" => false,
            other => return Err(ParseError(format!("line {number}: expected value {other}"))),
        };
        for status in [fields[3], fields[4]] {
            if !matches!(status, "" | "disagree" | "ok" | "unverified") {
                return Err(ParseError(format!("line {number}: solver status {status}")));
            }
        }
        let row = ReferenceRow {
            formula: fields[0].to_string(),
            model: fields[1].to_string(),
            expected,
        };
        row_to_problem(&table, &row)
            .map_err(|error| ParseError(format!("line {number}: {}", error.0)))?;
        table.rows.push(row);
    }
    if table.rows.len() != table.row_count {
        return Err(ParseError(format!(
            "header counts {} rows, found {}",
            table.row_count,
            table.rows.len()
        )));
    }
    Ok(table)
}

// --------------------------------------------------------------- the model

#[derive(Default)]
struct ModelBuilder {
    values: Vec<RealEvalValue>,
    constant_values: Vec<(String, u32)>,
    function_rows: HashMap<String, Vec<(Vec<u32>, u32)>>,
    function_defaults: HashMap<String, u32>,
    zero_rows: Vec<(u32, u32)>,
    zero_default: Option<u32>,
}

fn parse_value(text: &str) -> Result<RealEvalValue, ParseError> {
    match text {
        "true" => Ok(RealEvalValue::Boolean(true)),
        "false" => Ok(RealEvalValue::Boolean(false)),
        other if other.starts_with('U') => {
            let index: u32 = other[1..]
                .parse()
                .map_err(|_| ParseError(format!("member value {other}")))?;
            Ok(RealEvalValue::Member(RealMemberId {
                sort: RealSortId(0),
                index,
            }))
        }
        other => Ok(RealEvalValue::Real(
            RealRational::parse(other).ok_or_else(|| ParseError(format!("rational {other}")))?,
        )),
    }
}

fn value_index(index_text: &str) -> Result<u32, ParseError> {
    index_text
        .parse()
        .map_err(|_| ParseError(format!("value index {index_text}")))
}

fn parse_model(model: &str, builder: &mut ModelBuilder) -> Result<(), ParseError> {
    if model.is_empty() {
        return Err(ParseError("empty model".into()));
    }
    for token in model.split(';') {
        if token.is_empty() {
            continue;
        }
        if let Some(rest) = token.strip_prefix('V') {
            let (index_text, value_text) = rest
                .split_once('=')
                .ok_or_else(|| ParseError(format!("value token {token}")))?;
            let index = value_index(index_text)?;
            let value = parse_value(value_text)?;
            match builder.values.get_mut(table_index(index)) {
                Some(slot) => *slot = value,
                None => builder.values.push(value),
            }
        } else if let Some(rest) = token.strip_prefix('C') {
            let (name, index_text) = rest
                .split_once('=')
                .ok_or_else(|| ParseError(format!("constant token {token}")))?;
            builder
                .constant_values
                .push((name.to_string(), value_index(index_text)?));
        } else if let Some(rest) = token.strip_prefix('F') {
            let (signature, result_text) = rest
                .split_once("->")
                .ok_or_else(|| ParseError(format!("row token {token}")))?;
            let (name, arguments_text) = signature
                .split_once(':')
                .ok_or_else(|| ParseError(format!("row token {token}")))?;
            if arguments_text.is_empty() {
                return Err(ParseError(format!("row token {token}")));
            }
            let arguments: Vec<u32> = arguments_text
                .split(',')
                .map(value_index)
                .collect::<Result<_, _>>()?;
            builder
                .function_rows
                .entry(name.to_string())
                .or_default()
                .push((arguments, value_index(result_text)?));
        } else if let Some(rest) = token.strip_prefix('D') {
            let (name, index_text) = rest
                .split_once('=')
                .ok_or_else(|| ParseError(format!("default token {token}")))?;
            builder
                .function_defaults
                .insert(name.to_string(), value_index(index_text)?);
        } else if let Some(rest) = token.strip_prefix('Z') {
            if let Some(default_text) = rest.strip_prefix("*=") {
                builder.zero_default = Some(value_index(default_text)?);
            } else {
                let (argument_text, result_text) = rest
                    .split_once("->")
                    .ok_or_else(|| ParseError(format!("zero token {token}")))?;
                builder
                    .zero_rows
                    .push((value_index(argument_text)?, value_index(result_text)?));
            }
        } else {
            return Err(ParseError(format!("model token {token}")));
        }
    }
    Ok(())
}

// ------------------------------------------------------------- the formula

#[derive(Clone)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
}

fn tokenize_formula<'a>(text: &'a str) -> Vec<Token<'a>> {
    let mut delimiters: Vec<(usize, bool)> = Vec::new();
    for (index, character) in text.char_indices() {
        if character == '(' || character == ')' {
            delimiters.push((index, character == '('));
        }
    }
    let mut depth = 0i32;
    for (_, open) in &delimiters {
        depth += if *open { 1 } else { -1 };
        if depth < 0 {
            return vec![];
        }
    }
    if depth != 0 {
        return vec![];
    }
    let mut tokens: Vec<Token<'a>> = Vec::new();
    let mut from = 0;
    for (index, open) in delimiters {
        for part in text[from..index].split_whitespace() {
            tokens.push(Token::Atom(part));
        }
        tokens.push(if open { Token::Open } else { Token::Close });
        from = index + 1;
    }
    for part in text[from..].split_whitespace() {
        tokens.push(Token::Atom(part));
    }
    tokens
}
struct FormulaBuilder {
    names: HashMap<String, u32>,
    symbol_sorts: Vec<RealSort>,
    nodes: Vec<RealNode>,
}

impl FormulaBuilder {
    fn push(
        &mut self,
        kind: RealNodeKind,
        args: Vec<u32>,
        sort: RealSort,
        constant: Option<RealRational>,
    ) -> u32 {
        self.nodes.push(RealNode {
            kind,
            sort,
            args: args.into_boxed_slice(),
            constant,
        });
        (self.nodes.len() - 1) as u32
    }

    fn arg_sort(&self, node: u32) -> RealSort {
        self.nodes[table_index(node)].sort
    }

    fn push_atom(&mut self, name: &str) -> Result<u32, ParseError> {
        if name == "true" || name == "false" {
            return Ok(self.push(
                RealNodeKind::BoolLiteral(name == "true"),
                Vec::new(),
                RealSort::Boolean,
                None,
            ));
        }
        if let Some(rational) = RealRational::parse(name) {
            return Ok(self.push(
                RealNodeKind::RealNumeral,
                Vec::new(),
                RealSort::Real,
                Some(rational),
            ));
        }
        let symbol = self
            .names
            .get(name)
            .ok_or_else(|| ParseError(format!("unknown name {name}")))?;
        let sort = self.symbol_sorts[table_index(*symbol)];
        Ok(self.push(RealNodeKind::Variable(*symbol), Vec::new(), sort, None))
    }
}

fn build_application(
    operator: &str,
    arguments: &[u32],
    table: &ReferenceTable,
    builder: &mut FormulaBuilder,
) -> Result<u32, ParseError> {
    let all_real = arguments
        .iter()
        .all(|argument| builder.arg_sort(*argument) == RealSort::Real);
    let all_boolean = arguments
        .iter()
        .all(|argument| builder.arg_sort(*argument) == RealSort::Boolean);
    match operator {
        "-" if arguments.len() == 1 && all_real => Ok(builder.push(
            RealNodeKind::UnaryMinus,
            arguments.to_vec(),
            RealSort::Real,
            None,
        )),
        "-" if arguments.len() >= 2 && all_real => {
            Ok(builder.push(RealNodeKind::Sub, arguments.to_vec(), RealSort::Real, None))
        }
        "+" if arguments.len() >= 2 && all_real => {
            Ok(builder.push(RealNodeKind::Add, arguments.to_vec(), RealSort::Real, None))
        }
        "*" if arguments.len() >= 2 && all_real => {
            Ok(builder.push(RealNodeKind::Mul, arguments.to_vec(), RealSort::Real, None))
        }
        "/" if arguments.len() == 2 && all_real => {
            Ok(builder.push(RealNodeKind::Div, arguments.to_vec(), RealSort::Real, None))
        }
        "<" if arguments.len() >= 2 && all_real => Ok(builder.push(
            RealNodeKind::LessThan,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "<=" if arguments.len() >= 2 && all_real => Ok(builder.push(
            RealNodeKind::LessEqual,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        ">" if arguments.len() >= 2 && all_real => Ok(builder.push(
            RealNodeKind::GreaterThan,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        ">=" if arguments.len() >= 2 && all_real => Ok(builder.push(
            RealNodeKind::GreaterEqual,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "=" | "distinct" if arguments.len() >= 2 => {
            let first = builder.arg_sort(arguments[0]);
            if !arguments
                .iter()
                .all(|argument| builder.arg_sort(*argument) == first)
            {
                return Err(ParseError(format!("{operator} is homogeneous")));
            }
            let kind = if operator == "=" {
                RealNodeKind::Equal
            } else {
                RealNodeKind::Distinct
            };
            Ok(builder.push(kind, arguments.to_vec(), RealSort::Boolean, None))
        }
        "ite" if arguments.len() == 3 => {
            if builder.arg_sort(arguments[0]) != RealSort::Boolean {
                return Err(ParseError("ite condition is Boolean".into()));
            }
            let sort = builder.arg_sort(arguments[1]);
            if builder.arg_sort(arguments[2]) != sort {
                return Err(ParseError("ite branches agree".into()));
            }
            Ok(builder.push(RealNodeKind::Itte, arguments.to_vec(), sort, None))
        }
        "not" if arguments.len() == 1 && all_boolean => Ok(builder.push(
            RealNodeKind::Not,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "and" if arguments.len() >= 2 && all_boolean => Ok(builder.push(
            RealNodeKind::And,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "or" if arguments.len() >= 2 && all_boolean => Ok(builder.push(
            RealNodeKind::Or,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "xor" if arguments.len() >= 2 && all_boolean => Ok(builder.push(
            RealNodeKind::Xor,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "=>" if arguments.len() >= 2 && all_boolean => Ok(builder.push(
            RealNodeKind::Implies,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        name => {
            let (_, argument_sorts, result_sort) = table
                .functions
                .iter()
                .find(|(function, _, _)| function == name)
                .ok_or_else(|| ParseError(format!("unknown operator {name}")))?;
            let symbol_id = *builder.names.get(name).expect("function names are mapped");
            if arguments.len() != argument_sorts.len() {
                return Err(ParseError(format!(
                    "{name} takes {} arguments",
                    argument_sorts.len()
                )));
            }
            for (argument, expected) in arguments.iter().zip(argument_sorts.iter()) {
                if builder.arg_sort(*argument) != *expected {
                    return Err(ParseError(format!("{name} argument sort")));
                }
            }
            Ok(builder.push(
                RealNodeKind::Function(symbol_id),
                arguments.to_vec(),
                *result_sort,
                None,
            ))
        }
    }
}

struct FormulaParser<'a> {
    table: &'a ReferenceTable,
    tokens: Vec<Token<'a>>,
    position: usize,
    builder: FormulaBuilder,
}

impl<'a> FormulaParser<'a> {
    fn take(&mut self) -> Option<Token<'a>> {
        let token = self.tokens.get(self.position).cloned();
        if token.is_some() {
            self.position += 1;
        }
        token
    }

    fn expr(&mut self) -> Result<u32, ParseError> {
        match self.take() {
            Some(Token::Open) => {
                let operator = match self.take() {
                    Some(Token::Atom(name)) => name,
                    _ => return Err(ParseError("empty application".into())),
                };
                let mut arguments = Vec::new();
                loop {
                    match self.tokens.get(self.position) {
                        Some(Token::Close) => {
                            self.take();
                            break;
                        }
                        Some(Token::Open) => arguments.push(self.expr()?),
                        Some(Token::Atom(name)) => {
                            let name = *name;
                            self.take();
                            arguments.push(self.builder.push_atom(name)?);
                        }
                        None => return Err(ParseError("unbalanced formula".into())),
                    }
                }
                if arguments.is_empty() {
                    return Err(ParseError(format!("{operator} takes arguments")));
                }
                build_application(operator, &arguments, self.table, &mut self.builder)
            }
            Some(Token::Atom(name)) => self.builder.push_atom(name),
            Some(Token::Close) => Err(ParseError("unexpected close".into())),
            None => Err(ParseError("empty formula".into())),
        }
    }
}

fn parse_formula(
    text: &str,
    table: &ReferenceTable,
    builder: FormulaBuilder,
) -> Result<(u32, Vec<RealNode>), ParseError> {
    let tokens = tokenize_formula(text);
    if tokens.is_empty() {
        return Err(ParseError("unbalanced formula".into()));
    }
    let mut parser = FormulaParser {
        table,
        tokens,
        position: 0,
        builder,
    };
    let root = parser.expr()?;
    if parser.position != parser.tokens.len() {
        return Err(ParseError("trailing tokens".into()));
    }
    Ok((root, parser.builder.nodes))
}

// ------------------------------------------------------------------ the test

fn row_to_problem(
    table: &ReferenceTable,
    row: &ReferenceRow,
) -> Result<(Vec<RealNode>, RealModel), ParseError> {
    let mut names: HashMap<String, u32> = HashMap::new();
    let mut symbol_sorts = Vec::new();
    for name in &table.reals {
        names.insert(name.clone(), symbol_sorts.len() as u32);
        symbol_sorts.push(RealSort::Real);
    }
    for name in &table.bools {
        names.insert(name.clone(), symbol_sorts.len() as u32);
        symbol_sorts.push(RealSort::Boolean);
    }
    for (name, _, result_sort) in &table.functions {
        names.insert(name.clone(), symbol_sorts.len() as u32);
        symbol_sorts.push(*result_sort);
    }
    for name in &table.members {
        names.insert(name.clone(), symbol_sorts.len() as u32);
        symbol_sorts.push(RealSort::Declared(RealSortId(0)));
    }
    let builder = FormulaBuilder {
        names,
        symbol_sorts,
        nodes: Vec::new(),
    };
    let (root, nodes) = parse_formula(&row.formula, table, builder)?;
    if nodes[table_index(root)].sort != RealSort::Boolean {
        return Err(ParseError("the formula root must be Boolean".into()));
    }

    let mut model = ModelBuilder::default();
    parse_model(&row.model, &mut model)?;

    let symbols: Vec<RealSymbol> = table
        .reals
        .iter()
        .map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Real,
            argument_sorts: Box::new([]),
        })
        .chain(table.bools.iter().map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Boolean,
            argument_sorts: Box::new([]),
        }))
        .chain(
            table
                .functions
                .iter()
                .map(|(name, argument_sorts, result_sort)| RealSymbol {
                    name: name.clone(),
                    result_sort: *result_sort,
                    argument_sorts: argument_sorts.clone().into_boxed_slice(),
                }),
        )
        .chain(table.members.iter().map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Declared(RealSortId(0)),
            argument_sorts: Box::new([]),
        }))
        .collect();
    let constant_value = |name: &str| -> Option<u32> {
        model
            .constant_values
            .iter()
            .find(|(found, _)| found == name)
            .map(|(_, value)| *value)
    };
    let symbol_values: Vec<Option<u32>> = symbols
        .iter()
        .map(|symbol| {
            if symbol.argument_sorts.is_empty() {
                Ok(Some(constant_value(&symbol.name).ok_or_else(|| {
                    ParseError(format!("no value for {}", symbol.name))
                })?))
            } else {
                Ok(None)
            }
        })
        .collect::<Result<Vec<_>, ParseError>>()?;
    let interpretations: Vec<Option<RealFunctionInterpretation>> = symbols
        .iter()
        .map(|symbol| {
            if symbol.argument_sorts.is_empty() {
                return Ok(None);
            }
            let rows = model
                .function_rows
                .get(&symbol.name)
                .cloned()
                .unwrap_or_default();
            let default = *model
                .function_defaults
                .get(&symbol.name)
                .ok_or_else(|| ParseError(format!("no default for {}", symbol.name)))?;
            Ok(Some(RealFunctionInterpretation {
                rows: rows
                    .into_iter()
                    .map(|(arguments, result)| RealFunctionRow {
                        arguments: arguments.clone().into_boxed_slice(),
                        result,
                    })
                    .collect(),
                default,
            }))
        })
        .collect::<Result<Vec<_>, ParseError>>()?;
    let exceptional = if let Some(default) = model.zero_default {
        vec![RealExceptionalInterpretation {
            operator: RealExceptionalOperator::Division,
            rows: model
                .zero_rows
                .into_iter()
                .map(|(numerator, result)| RealFunctionRow {
                    arguments: Box::new([numerator]),
                    result,
                })
                .collect(),
            default,
        }]
    } else {
        Vec::new()
    };
    Ok((
        nodes,
        RealModel {
            symbols: symbols.clone().into_boxed_slice(),
            values: model.values.clone().into_boxed_slice(),
            symbol_values: symbol_values.clone().into_boxed_slice(),
            interpretations: interpretations.clone().into_boxed_slice(),
            exceptional: exceptional.clone().into_boxed_slice(),
        },
    ))
}

fn evaluate_row(table: &ReferenceTable, row: &ReferenceRow) -> Result<bool, ParseError> {
    let (nodes, model) = row_to_problem(table, row)?;
    let root = (nodes.len() - 1) as u32;
    let roots = RealRoots {
        assertions: Box::new([RealRoot {
            node: root,
            position: 0,
        }]),
        assumptions: Box::new([]),
    };
    let control = CheckControl::new(&CheckLimits::default());
    match evaluate_originals(&nodes, &roots, &model, &RealLimits::unbounded(), &control) {
        RealEvaluation::Decided(verdict) => {
            assert_eq!(verdict.assertions.len(), 1);
            Ok(verdict.assertions[0])
        }
        other => Err(ParseError(format!("row did not decide: {other:?}"))),
    }
}

#[test]
fn every_reference_row_is_recomputed_exactly() {
    let text = std::fs::read_to_string(fixture_path()).expect("the reference table is checked in");
    let table = parse_table(&text).expect("the reference table parses");
    for (index, row) in table.rows.iter().enumerate() {
        let found =
            evaluate_row(&table, row).unwrap_or_else(|error| panic!("row {index}: {error}"));
        assert_eq!(
            found, row.expected,
            "row {index}: {}\n{}",
            row.formula, row.model
        );
    }
}

#[test]
fn the_header_count_matches_the_rows() {
    let text = std::fs::read_to_string(fixture_path()).expect("the reference table is checked in");
    let table = parse_table(&text).expect("the reference table parses");
    assert_eq!(table.rows.len(), table.row_count);
    assert!(table.rows.len() >= 2000, "the corpus floor is 2000 rows");
}

#[test]
fn a_malformed_row_is_rejected() {
    let text = std::fs::read_to_string(fixture_path()).expect("the reference table is checked in");
    let mut lines: Vec<String> = text.lines().map(ToString::to_string).collect();
    let last = lines.pop().expect("rows present");
    let mut fields: Vec<&str> = last.split('\t').collect();
    fields[0] = "(not";
    lines.push(fields.join("\t"));
    assert!(parse_table(&lines.join("\n")).is_err());
}

#[test]
fn an_unknown_operator_is_rejected() {
    let text = std::fs::read_to_string(fixture_path()).expect("the reference table is checked in");
    let mut lines: Vec<String> = text.lines().map(ToString::to_string).collect();
    let last = lines.pop().expect("rows present");
    let mut fields: Vec<&str> = last.split('\t').collect();
    fields[0] = "(power x x)";
    lines.push(fields.join("\t"));
    assert!(parse_table(&lines.join("\n")).is_err());
}

#[test]
fn a_short_table_is_rejected() {
    let text = std::fs::read_to_string(fixture_path()).expect("the reference table is checked in");
    let lines: Vec<&str> = text.lines().collect();
    assert!(parse_table(&lines[..lines.len() - 1].join("\n")).is_err());
}

#[test]
fn an_unknown_kind_stays_incomplete_at_the_api() {
    // The table reader refuses operators outside the signature; at the API
    // level a recognized-but-unbuilt kind is incomplete, never a value.
    let mut nodes = vec![RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse("4").unwrap()),
    }];
    nodes.push(RealNode {
        kind: RealNodeKind::Power,
        sort: RealSort::Real,
        args: Box::new([0, 0]),
        constant: None,
    });
    nodes.push(RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse("5").unwrap()),
    });
    nodes.push(RealNode {
        kind: RealNodeKind::Equal,
        sort: RealSort::Boolean,
        args: Box::new([1, 2]),
        constant: None,
    });
    let model = RealModel {
        symbols: Box::new([]),
        values: Box::new([]),
        symbol_values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    };
    let roots = RealRoots {
        assertions: Box::new([]),
        assumptions: Box::new([RealRoot {
            node: 3,
            position: 0,
        }]),
    };
    assert_eq!(
        evaluate_originals(
            &nodes,
            &roots,
            &model,
            &RealLimits::unbounded(),
            &CheckControl::new(&CheckLimits::default()),
        ),
        RealEvaluation::Incomplete(RealIncomplete::NotSupported {
            node: 1,
            kind: RealNodeKind::Power,
        })
    );
}
