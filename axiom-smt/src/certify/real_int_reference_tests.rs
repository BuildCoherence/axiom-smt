//! The integer reference table: every row is an SMT-LIB formula, a
//! valuation, and an expected truth value computed by an independent
//! plain-Python evaluator and confirmed by two solvers. The reader
//! below turns the formula column into the node table and the model
//! column into the candidate, and the test recomputes every row with
//! the exact evaluator.

use super::*;
use crate::query::CheckLimits;
use std::collections::HashMap;
use std::path::PathBuf;

#[derive(Debug, PartialEq)]
struct IntReferenceRow {
    formula: String,
    model: String,
    expected: bool,
}

#[derive(Debug)]
struct IntReferenceTable {
    row_count: usize,
    ints: Vec<String>,
    reals: Vec<String>,
    bools: Vec<String>,
    functions: Vec<(String, Vec<RealSort>, RealSort)>,
    rows: Vec<IntReferenceRow>,
}

#[derive(Debug)]
struct IntParseError(String);

impl std::fmt::Display for IntParseError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

fn fixture_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("fixtures")
        .join("int")
        .join("vectors.tsv")
}

fn parse_sort(token: &str) -> Result<RealSort, IntParseError> {
    match token {
        "R" => Ok(RealSort::Real),
        "I" => Ok(RealSort::Int),
        "B" => Ok(RealSort::Boolean),
        other => Err(IntParseError(format!("unknown sort {other}"))),
    }
}

fn parse_header(line: &str, table: &mut IntReferenceTable) -> Result<(), IntParseError> {
    let (key, value) = line
        .split_once(':')
        .ok_or_else(|| IntParseError(format!("header field {line}")))?;
    let key = key.trim();
    let value = value.trim();
    match key {
        "format" if value == "int-eval-vectors v1" => {}
        "rows" => {
            table.row_count = value
                .parse()
                .map_err(|_| IntParseError("row count".into()))?;
        }
        "columns" if value == "formula model expected cvc5 z3" => {}
        "ints" => table.ints = value.split_whitespace().map(ToString::to_string).collect(),
        "real" => table.reals = value.split_whitespace().map(ToString::to_string).collect(),
        "bool" => table.bools = value.split_whitespace().map(ToString::to_string).collect(),
        "func" => {
            let (signature, result) = value
                .split_once(" -> ")
                .ok_or_else(|| IntParseError(format!("function signature {value}")))?;
            let parts: Vec<&str> = signature.split_whitespace().collect();
            if parts.len() < 2 {
                return Err(IntParseError(format!("function signature {value}")));
            }
            let name = parts[0].to_string();
            let argument_sorts = parts[1..]
                .iter()
                .map(|sort| parse_sort(sort))
                .collect::<Result<_, _>>()?;
            let result_sort = parse_sort(result)?;
            table.functions.push((name, argument_sorts, result_sort));
        }
        "tool_sha256" | "cvc5_sha256" | "cvc5_version" | "cvc5_flags" | "z3_sha256"
        | "z3_version" | "z3_flags" | "semantics" => {}
        _ => return Err(IntParseError(format!("bad header key {key}"))),
    }
    Ok(())
}

fn parse_table(text: &str) -> Result<IntReferenceTable, IntParseError> {
    let mut table = IntReferenceTable {
        row_count: 0,
        ints: Vec::new(),
        reals: Vec::new(),
        bools: Vec::new(),
        functions: Vec::new(),
        rows: Vec::new(),
    };
    let mut seen_columns = false;
    for (number, line) in text.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        if let Some(body) = line.strip_prefix('#') {
            parse_header(body, &mut table)?;
            continue;
        }
        if !seen_columns {
            seen_columns = true;
            continue; // the column header row
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 5 {
            return Err(IntParseError(format!(
                "line {number}: expected 5 fields, found {}",
                fields.len()
            )));
        }
        let expected = match fields[2] {
            "true" => true,
            "false" => false,
            other => {
                return Err(IntParseError(format!(
                    "line {number}: expected value {other}"
                )))
            }
        };
        for status in [fields[3], fields[4]] {
            if !matches!(status, "" | "disagree" | "ok" | "unverified") {
                return Err(IntParseError(format!(
                    "line {number}: solver status {status}"
                )));
            }
        }
        let row = IntReferenceRow {
            formula: fields[0].to_string(),
            model: fields[1].to_string(),
            expected,
        };
        row_to_problem(&table, &row)
            .map_err(|error| IntParseError(format!("line {number}: {}", error.0)))?;
        table.rows.push(row);
    }
    if table.rows.len() != table.row_count {
        return Err(IntParseError(format!(
            "header counts {} rows, found {}",
            table.row_count,
            table.rows.len()
        )));
    }
    Ok(table)
}

// --------------------------------------------------------------- the model

#[derive(Default)]
struct IntModelBuilder {
    values: Vec<RealEvalValue>,
    constant_values: Vec<(String, u32)>,
    function_rows: HashMap<String, Vec<(Vec<u32>, u32)>>,
    function_defaults: HashMap<String, u32>,
    zero_rows: HashMap<RealExceptionalOperator, Vec<(u32, u32)>>,
    zero_defaults: HashMap<RealExceptionalOperator, u32>,
}

fn parse_value(text: &str) -> Result<RealEvalValue, IntParseError> {
    match text {
        "true" => Ok(RealEvalValue::Boolean(true)),
        "false" => Ok(RealEvalValue::Boolean(false)),
        // A real is written with a decimal point or a fraction bar; a
        // bare integer, optionally negative, is an integer value.
        _ if text.contains('.') || text.contains('/') => Ok(RealEvalValue::Real(
            RealRational::parse(text).ok_or_else(|| IntParseError(format!("rational {text}")))?,
        )),
        other => Ok(RealEvalValue::Int(
            Integer::from_str(other).map_err(|_| IntParseError(format!("integer {other}")))?,
        )),
    }
}

fn value_index(index_text: &str) -> Result<u32, IntParseError> {
    index_text
        .parse()
        .map_err(|_| IntParseError(format!("value index {index_text}")))
}

fn parse_model(model: &str, builder: &mut IntModelBuilder) -> Result<(), IntParseError> {
    if model.is_empty() {
        return Err(IntParseError("empty model".into()));
    }
    for token in model.split(';') {
        if token.is_empty() {
            continue;
        }
        if let Some(rest) = token.strip_prefix('V') {
            let (index_text, value_text) = rest
                .split_once('=')
                .ok_or_else(|| IntParseError(format!("value token {token}")))?;
            let index = value_index(index_text)?;
            let value = parse_value(value_text)?;
            match builder.values.get_mut(table_index(index)) {
                Some(slot) => *slot = value,
                None => builder.values.push(value),
            }
        } else if let Some(rest) = token.strip_prefix('C') {
            let (name, index_text) = rest
                .split_once('=')
                .ok_or_else(|| IntParseError(format!("constant token {token}")))?;
            builder
                .constant_values
                .push((name.to_string(), value_index(index_text)?));
        } else if let Some(rest) = token.strip_prefix('F') {
            let (signature, result_text) = rest
                .split_once("->")
                .ok_or_else(|| IntParseError(format!("row token {token}")))?;
            let (name, arguments_text) = signature
                .split_once(':')
                .ok_or_else(|| IntParseError(format!("row token {token}")))?;
            if arguments_text.is_empty() {
                return Err(IntParseError(format!("row token {token}")));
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
                .ok_or_else(|| IntParseError(format!("default token {token}")))?;
            builder
                .function_defaults
                .insert(name.to_string(), value_index(index_text)?);
        } else if let Some(rest) = token.strip_prefix("Zd") {
            let operator = RealExceptionalOperator::IntegerDivision;
            if let Some(default_text) = rest.strip_prefix("*=") {
                builder
                    .zero_defaults
                    .insert(operator, value_index(default_text)?);
            } else {
                let (argument_text, result_text) = rest
                    .split_once("->")
                    .ok_or_else(|| IntParseError(format!("zero token {token}")))?;
                builder
                    .zero_rows
                    .entry(operator)
                    .or_default()
                    .push((value_index(argument_text)?, value_index(result_text)?));
            }
        } else if let Some(rest) = token.strip_prefix("Zm") {
            let operator = RealExceptionalOperator::IntegerModulus;
            if let Some(default_text) = rest.strip_prefix("*=") {
                builder
                    .zero_defaults
                    .insert(operator, value_index(default_text)?);
            } else {
                let (argument_text, result_text) = rest
                    .split_once("->")
                    .ok_or_else(|| IntParseError(format!("zero token {token}")))?;
                builder
                    .zero_rows
                    .entry(operator)
                    .or_default()
                    .push((value_index(argument_text)?, value_index(result_text)?));
            }
        } else {
            return Err(IntParseError(format!("model token {token}")));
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
    for (index, open) in &delimiters {
        for part in text[from..*index].split_whitespace() {
            tokens.push(Token::Atom(part));
        }
        tokens.push(if *open { Token::Open } else { Token::Close });
        from = index + 1;
    }
    for part in text[from..].split_whitespace() {
        tokens.push(Token::Atom(part));
    }
    tokens
}

struct IntFormulaBuilder {
    names: HashMap<String, u32>,
    symbol_sorts: Vec<RealSort>,
    nodes: Vec<RealNode>,
}

impl IntFormulaBuilder {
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

    fn push_atom(&mut self, name: &str) -> Result<u32, IntParseError> {
        if name == "true" || name == "false" {
            return Ok(self.push(
                RealNodeKind::BoolLiteral(name == "true"),
                Vec::new(),
                RealSort::Boolean,
                None,
            ));
        }
        // An integer literal is a bare digit string, optionally
        // negative; a real literal carries a decimal point.
        let digits = name.strip_prefix('-').unwrap_or(name);
        if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
            let constant = RealRational::from_parts(
                Integer::from_str(digits)
                    .map_err(|_| IntParseError(format!("integer literal {name}")))?,
                Integer::from(1),
            );
            if name.starts_with('-') {
                return Ok(self.push(
                    RealNodeKind::IntNumeral,
                    Vec::new(),
                    RealSort::Int,
                    Some(constant.negated()),
                ));
            }
            return Ok(self.push(
                RealNodeKind::IntNumeral,
                Vec::new(),
                RealSort::Int,
                Some(constant),
            ));
        }
        if name.contains('.') {
            let constant = RealRational::parse(name)
                .ok_or_else(|| IntParseError(format!("real literal {name}")))?;
            return Ok(self.push(
                RealNodeKind::RealNumeral,
                Vec::new(),
                RealSort::Real,
                Some(constant),
            ));
        }
        let symbol = self
            .names
            .get(name)
            .ok_or_else(|| IntParseError(format!("unknown name {name}")))?;
        let sort = self.symbol_sorts[table_index(*symbol)];
        Ok(self.push(RealNodeKind::Variable(*symbol), Vec::new(), sort, None))
    }
}

/// The one sort a numeric operator's arguments must all carry.
fn numeric_sort(arguments: &[u32], builder: &IntFormulaBuilder) -> Option<RealSort> {
    let first = builder.arg_sort(arguments[0]);
    if !matches!(first, RealSort::Real | RealSort::Int) {
        return None;
    }
    if arguments[1..]
        .iter()
        .all(|argument| builder.arg_sort(*argument) == first)
    {
        Some(first)
    } else {
        None
    }
}

fn build_application(
    operator: &str,
    arguments: &[u32],
    table: &IntReferenceTable,
    builder: &mut IntFormulaBuilder,
) -> Result<u32, IntParseError> {
    let all_boolean = arguments
        .iter()
        .all(|argument| builder.arg_sort(*argument) == RealSort::Boolean);
    let all_int = arguments
        .iter()
        .all(|argument| builder.arg_sort(*argument) == RealSort::Int);
    let all_real = arguments
        .iter()
        .all(|argument| builder.arg_sort(*argument) == RealSort::Real);
    match operator {
        "-" if arguments.len() == 1 && (all_int || all_real) => Ok(builder.push(
            RealNodeKind::UnaryMinus,
            arguments.to_vec(),
            builder.arg_sort(arguments[0]),
            None,
        )),
        "-" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::Sub,
                arguments.to_vec(),
                builder.arg_sort(arguments[0]),
                None,
            )),
        "+" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::Add,
                arguments.to_vec(),
                builder.arg_sort(arguments[0]),
                None,
            )),
        "*" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::Mul,
                arguments.to_vec(),
                builder.arg_sort(arguments[0]),
                None,
            )),
        "/" if arguments.len() == 2 && all_real => {
            Ok(builder.push(RealNodeKind::Div, arguments.to_vec(), RealSort::Real, None))
        }
        "div" if arguments.len() == 2 && all_int => Ok(builder.push(
            RealNodeKind::IntDiv,
            arguments.to_vec(),
            RealSort::Int,
            None,
        )),
        "mod" if arguments.len() == 2 && all_int => Ok(builder.push(
            RealNodeKind::IntMod,
            arguments.to_vec(),
            RealSort::Int,
            None,
        )),
        "abs" if arguments.len() == 1 && all_int => Ok(builder.push(
            RealNodeKind::IntAbs,
            arguments.to_vec(),
            RealSort::Int,
            None,
        )),
        "to_real" if arguments.len() == 1 && all_int => Ok(builder.push(
            RealNodeKind::ToReal,
            arguments.to_vec(),
            RealSort::Real,
            None,
        )),
        "to_int" if arguments.len() == 1 && all_real => {
            Ok(builder.push(RealNodeKind::ToInt, arguments.to_vec(), RealSort::Int, None))
        }
        "is_int" if arguments.len() == 1 && all_real => Ok(builder.push(
            RealNodeKind::IsInt,
            arguments.to_vec(),
            RealSort::Boolean,
            None,
        )),
        "<" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::LessThan,
                arguments.to_vec(),
                RealSort::Boolean,
                None,
            )),
        "<=" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::LessEqual,
                arguments.to_vec(),
                RealSort::Boolean,
                None,
            )),
        ">" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
                RealNodeKind::GreaterThan,
                arguments.to_vec(),
                RealSort::Boolean,
                None,
            )),
        ">=" if arguments.len() >= 2 && numeric_sort(arguments, builder).is_some() => Ok(builder
            .push(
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
                return Err(IntParseError(format!("{operator} is homogeneous")));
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
                return Err(IntParseError("ite condition is Boolean".into()));
            }
            let sort = builder.arg_sort(arguments[1]);
            if builder.arg_sort(arguments[2]) != sort {
                return Err(IntParseError("ite branches agree".into()));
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
        name => {
            let (_, argument_sorts, result_sort) = table
                .functions
                .iter()
                .find(|(function, _, _)| function == name)
                .ok_or_else(|| IntParseError(format!("unknown operator {name}")))?;
            let symbol_id = *builder.names.get(name).expect("function names are mapped");
            if arguments.len() != argument_sorts.len() {
                return Err(IntParseError(format!(
                    "{name} takes {} arguments",
                    argument_sorts.len()
                )));
            }
            for (argument, expected) in arguments.iter().zip(argument_sorts.iter()) {
                if builder.arg_sort(*argument) != *expected {
                    return Err(IntParseError(format!("{name} argument sort")));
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

struct IntFormulaParser<'a> {
    table: &'a IntReferenceTable,
    tokens: Vec<Token<'a>>,
    position: usize,
    builder: IntFormulaBuilder,
}

impl<'a> IntFormulaParser<'a> {
    fn take(&mut self) -> Option<Token<'a>> {
        let token = self.tokens.get(self.position).cloned();
        if token.is_some() {
            self.position += 1;
        }
        token
    }

    fn expr(&mut self) -> Result<u32, IntParseError> {
        match self.take() {
            Some(Token::Open) => {
                let operator = match self.take() {
                    Some(Token::Atom(name)) => name,
                    _ => return Err(IntParseError("empty application".into())),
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
                        None => return Err(IntParseError("unbalanced formula".into())),
                    }
                }
                if arguments.is_empty() {
                    return Err(IntParseError(format!("{operator} takes arguments")));
                }
                build_application(operator, &arguments, self.table, &mut self.builder)
            }
            Some(Token::Atom(name)) => self.builder.push_atom(name),
            Some(Token::Close) => Err(IntParseError("unexpected close".into())),
            None => Err(IntParseError("empty formula".into())),
        }
    }
}

fn parse_formula(
    text: &str,
    table: &IntReferenceTable,
    builder: IntFormulaBuilder,
) -> Result<(u32, Vec<RealNode>), IntParseError> {
    let tokens = tokenize_formula(text);
    if tokens.is_empty() {
        return Err(IntParseError("unbalanced formula".into()));
    }
    let mut parser = IntFormulaParser {
        table,
        tokens,
        position: 0,
        builder,
    };
    let root = parser.expr()?;
    if parser.position != parser.tokens.len() {
        return Err(IntParseError("trailing tokens".into()));
    }
    Ok((root, parser.builder.nodes))
}

// ------------------------------------------------------------------ the test

fn row_to_problem(
    table: &IntReferenceTable,
    row: &IntReferenceRow,
) -> Result<(Vec<RealNode>, RealModel), IntParseError> {
    let mut names: HashMap<String, u32> = HashMap::new();
    let mut symbol_sorts = Vec::new();
    for name in &table.ints {
        names.insert(name.clone(), symbol_sorts.len() as u32);
        symbol_sorts.push(RealSort::Int);
    }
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
    let builder = IntFormulaBuilder {
        names,
        symbol_sorts,
        nodes: Vec::new(),
    };
    let (root, nodes) = parse_formula(&row.formula, table, builder)?;
    if nodes[table_index(root)].sort != RealSort::Boolean {
        return Err(IntParseError("the formula root must be Boolean".into()));
    }

    let mut model = IntModelBuilder::default();
    parse_model(&row.model, &mut model)?;

    let symbols: Vec<RealSymbol> = table
        .ints
        .iter()
        .map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Int,
            argument_sorts: Box::new([]),
        })
        .chain(table.reals.iter().map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Real,
            argument_sorts: Box::new([]),
        }))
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
                    IntParseError(format!("no value for {}", symbol.name))
                })?))
            } else {
                Ok(None)
            }
        })
        .collect::<Result<Vec<_>, IntParseError>>()?;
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
                .ok_or_else(|| IntParseError(format!("no default for {}", symbol.name)))?;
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
        .collect::<Result<Vec<_>, IntParseError>>()?;
    let zero_rows = model.zero_rows;
    let zero_defaults = model.zero_defaults;
    let mut exceptional = Vec::new();
    for operator in [
        RealExceptionalOperator::IntegerDivision,
        RealExceptionalOperator::IntegerModulus,
    ] {
        if zero_defaults.contains_key(&operator) || zero_rows.contains_key(&operator) {
            exceptional.push(RealExceptionalInterpretation {
                operator,
                rows: zero_rows
                    .get(&operator)
                    .map(|rows| {
                        rows.iter()
                            .map(|(numerator, result)| RealFunctionRow {
                                arguments: Box::new([*numerator]),
                                result: *result,
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                default: *zero_defaults
                    .get(&operator)
                    .ok_or_else(|| IntParseError(format!("no zero default for {operator:?}")))?,
            });
        }
    }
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

fn evaluate_row(table: &IntReferenceTable, row: &IntReferenceRow) -> Result<bool, IntParseError> {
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
        other => Err(IntParseError(format!("row did not decide: {other:?}"))),
    }
}

#[test]
fn every_int_reference_row_is_recomputed_exactly() {
    let text =
        std::fs::read_to_string(fixture_path()).expect("the integer reference table is checked in");
    let table = parse_table(&text).expect("the integer reference table parses");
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
fn the_int_header_count_matches_the_rows() {
    let text =
        std::fs::read_to_string(fixture_path()).expect("the integer reference table is checked in");
    let table = parse_table(&text).expect("the integer reference table parses");
    assert_eq!(table.rows.len(), table.row_count);
    assert!(table.rows.len() >= 2000, "the corpus floor is 2000 rows");
}

#[test]
fn a_malformed_int_row_is_rejected() {
    let text =
        std::fs::read_to_string(fixture_path()).expect("the integer reference table is checked in");
    let mut lines: Vec<String> = text.lines().map(ToString::to_string).collect();
    let last = lines.pop().expect("rows present");
    let mut fields: Vec<&str> = last.split('\t').collect();
    fields[0] = "(not";
    lines.push(fields.join("\t"));
    assert!(parse_table(&lines.join("\n")).is_err());
}

#[test]
fn an_unknown_int_operator_is_rejected() {
    let text =
        std::fs::read_to_string(fixture_path()).expect("the integer reference table is checked in");
    let mut lines: Vec<String> = text.lines().map(ToString::to_string).collect();
    let last = lines.pop().expect("rows present");
    let mut fields: Vec<&str> = last.split('\t').collect();
    fields[0] = "(power x x)";
    lines.push(fields.join("\t"));
    assert!(parse_table(&lines.join("\n")).is_err());
}

#[test]
fn a_short_int_table_is_rejected() {
    let text =
        std::fs::read_to_string(fixture_path()).expect("the integer reference table is checked in");
    let lines: Vec<&str> = text.lines().collect();
    assert!(parse_table(&lines[..lines.len() - 1].join("\n")).is_err());
}
