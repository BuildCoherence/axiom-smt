//! Structural validation of the table and the model.
//!
//! The whole table is checked for shape before any value is computed:
//! every node's kind, arity, and argument sorts; every symbol's value
//! and every interpretation's rows; the exceptional operators' rows;
//! and the table lengths, so a 32-bit identifier addresses a real row.

use super::*;
use crate::check_control::ProducerFailure;

type ValidationResult<T> = Result<T, ProducerFailure<RealArtifactError>>;

fn validation_outcome(failure: ProducerFailure<RealArtifactError>) -> RealEvaluation {
    match failure {
        ProducerFailure::Invalid(error) => RealEvaluation::Rejected(error),
        ProducerFailure::Stopped(reason) => RealEvaluation::Stopped(reason),
    }
}

/// Every table is addressed by 32-bit identifiers, so every table must
/// be that short; this check rejects a longer one before an index is
/// cast. The casts it guards, each at its use site: `index as u32` over
/// the node table (Nodes), `index as u32` over the model's values
/// (Values), `symbol as u32` over the symbols (Symbols), `at as u32`
/// over the exceptional operators (Exceptional), `index as u32` over
/// the roots (Roots), and `row as u32` / `earlier as u32` inside one
/// function interpretation's rows (FunctionRows) or one exceptional
/// operator's rows (ExceptionalRows).
pub(super) fn table_lengths_fit(
    nodes: usize,
    values: usize,
    symbols: usize,
    exceptional: usize,
    roots: usize,
    function_rows: &[usize],
    exceptional_rows: &[usize],
) -> Result<(), RealArtifactError> {
    const LIMIT: usize = u32::MAX as usize;
    let too_large =
        |site: RealTableSite, found: usize| RealArtifactError::TableTooLarge { site, found };
    if nodes > LIMIT {
        return Err(too_large(RealTableSite::Nodes, nodes));
    }
    if values > LIMIT {
        return Err(too_large(RealTableSite::Values, values));
    }
    if symbols > LIMIT {
        return Err(too_large(RealTableSite::Symbols, symbols));
    }
    if exceptional > LIMIT {
        return Err(too_large(RealTableSite::Exceptional, exceptional));
    }
    if roots > LIMIT {
        return Err(too_large(RealTableSite::Roots, roots));
    }
    // The site identifiers below stay in range: the symbol and
    // exceptional counts were checked against the same limit above.
    for (symbol, rows) in function_rows.iter().enumerate() {
        if *rows > LIMIT {
            return Err(too_large(RealTableSite::FunctionRows(symbol as u32), *rows));
        }
    }
    for (at, rows) in exceptional_rows.iter().enumerate() {
        if *rows > LIMIT {
            return Err(too_large(RealTableSite::ExceptionalRows(at as u32), *rows));
        }
    }
    Ok(())
}

pub(super) fn validate_table(
    nodes: &[RealNode],
    roots: &RealRoots,
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> Result<(), RealEvaluation> {
    let function_rows: Vec<usize> = model
        .interpretations
        .iter()
        .map(|interpretation| {
            poller.visit().map_err(RealEvaluation::Stopped)?;
            Ok(interpretation
                .as_ref()
                .map_or(0, |interpretation| interpretation.rows.len()))
        })
        .collect::<Result<_, RealEvaluation>>()?;
    let exceptional_rows: Vec<usize> = model
        .exceptional
        .iter()
        .map(|exceptional| {
            poller.visit().map_err(RealEvaluation::Stopped)?;
            Ok(exceptional.rows.len())
        })
        .collect::<Result<_, RealEvaluation>>()?;
    table_lengths_fit(
        nodes.len(),
        model.values.len(),
        model.symbols.len(),
        model.exceptional.len(),
        roots
            .assertions
            .len()
            .saturating_add(roots.assumptions.len()),
        &function_rows,
        &exceptional_rows,
    )
    .map_err(RealEvaluation::Rejected)?;
    validate_model(model, poller)?;
    for (index, node) in nodes.iter().enumerate() {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        validate_node(node, index as u32, nodes, model, poller).map_err(validation_outcome)?;
    }
    for (index, root) in roots
        .assertions
        .iter()
        .chain(roots.assumptions.iter())
        .enumerate()
    {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        if table_index(root.node) >= nodes.len() {
            return Err(RealEvaluation::Rejected(
                RealArtifactError::RootNodeOutOfTable {
                    root: index as u32,
                    node: root.node,
                },
            ));
        }
        let sort = nodes[table_index(root.node)].sort;
        if sort != RealSort::Boolean {
            return Err(RealEvaluation::Rejected(
                RealArtifactError::RootNotBoolean {
                    root: index as u32,
                    node: root.node,
                    sort,
                },
            ));
        }
    }
    Ok(())
}

fn validate_node(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    if node.constant.is_some()
        && !matches!(
            node.kind,
            RealNodeKind::RealNumeral | RealNodeKind::IntNumeral
        )
    {
        return Err(RealArtifactError::UnexpectedNumeral { node: index }.into());
    }
    for argument in &node.args {
        poller.visit().map_err(ProducerFailure::Stopped)?;
        if *argument >= index {
            return Err(RealArtifactError::ArgumentNotEarlier {
                node: index,
                argument: *argument,
            }
            .into());
        }
    }
    match node.kind {
        RealNodeKind::Variable(symbol_id) => {
            expect_arity(node, index, 0)?;
            let symbol = symbol_entry(symbol_id, index, model)?;
            if !symbol.argument_sorts.is_empty() {
                return Err(RealArtifactError::VariableSymbolIsFunction {
                    node: index,
                    symbol: symbol_id,
                }
                .into());
            }
            expect_sort(node, index, symbol.result_sort)?;
        }
        RealNodeKind::RealNumeral => {
            expect_arity(node, index, 0)?;
            expect_sort(node, index, RealSort::Real)?;
            let constant = node
                .constant
                .as_ref()
                .ok_or(RealArtifactError::MissingNumeral { node: index })?;
            check_rational(constant, RealValueSite::Numeral(index))?;
        }
        RealNodeKind::IntNumeral => {
            expect_arity(node, index, 0)?;
            expect_sort(node, index, RealSort::Int)?;
            let constant = node
                .constant
                .as_ref()
                .ok_or(RealArtifactError::MissingNumeral { node: index })?;
            check_rational(constant, RealValueSite::Numeral(index))?;
            if !constant.denominator().eq(&Integer::from(1)) {
                return Err(RealArtifactError::MalformedRational {
                    site: RealValueSite::Numeral(index),
                    defect: RealRationalDefect::NonInteger,
                }
                .into());
            }
        }
        RealNodeKind::BoolLiteral(_) => {
            expect_arity(node, index, 0)?;
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::UnaryMinus => {
            expect_arity(node, index, 1)?;
            let sort = expect_numeric_args(node, index, nodes, poller)?;
            expect_sort(node, index, sort)?;
        }
        RealNodeKind::Add | RealNodeKind::Mul | RealNodeKind::Sub => {
            expect_min_arity(node, index, 2)?;
            let sort = expect_numeric_args(node, index, nodes, poller)?;
            expect_sort(node, index, sort)?;
        }
        RealNodeKind::Div => {
            expect_arity(node, index, 2)?;
            expect_real_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Real)?;
        }
        RealNodeKind::IntDiv | RealNodeKind::IntMod => {
            expect_arity(node, index, 2)?;
            expect_int_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Int)?;
        }
        RealNodeKind::IntAbs => {
            expect_arity(node, index, 1)?;
            expect_int_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Int)?;
        }
        RealNodeKind::ToReal => {
            expect_arity(node, index, 1)?;
            expect_int_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Real)?;
        }
        RealNodeKind::ToInt => {
            expect_arity(node, index, 1)?;
            expect_real_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Int)?;
        }
        RealNodeKind::IsInt => {
            expect_arity(node, index, 1)?;
            expect_real_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::LessThan
        | RealNodeKind::LessEqual
        | RealNodeKind::GreaterThan
        | RealNodeKind::GreaterEqual => {
            expect_min_arity(node, index, 2)?;
            expect_numeric_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::Equal | RealNodeKind::Distinct => {
            expect_min_arity(node, index, 2)?;
            let first = argument_sort(node, 0, nodes);
            for argument in &node.args {
                poller.visit().map_err(ProducerFailure::Stopped)?;
                let found = nodes[table_index(*argument)].sort;
                if found != first {
                    return Err(RealArtifactError::ArgumentSort {
                        node: index,
                        argument: *argument,
                        expected: first,
                        found,
                    }
                    .into());
                }
            }
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::Itte => {
            expect_arity(node, index, 3)?;
            let condition = nodes[table_index(node.args[0])].sort;
            if condition != RealSort::Boolean {
                return Err(RealArtifactError::ArgumentSort {
                    node: index,
                    argument: node.args[0],
                    expected: RealSort::Boolean,
                    found: condition,
                }
                .into());
            }
            let branch = nodes[table_index(node.args[1])].sort;
            let other = nodes[table_index(node.args[2])].sort;
            if other != branch {
                return Err(RealArtifactError::ArgumentSort {
                    node: index,
                    argument: node.args[2],
                    expected: branch,
                    found: other,
                }
                .into());
            }
            expect_sort(node, index, branch)?;
        }
        RealNodeKind::Not => {
            expect_arity(node, index, 1)?;
            expect_boolean_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::And | RealNodeKind::Or | RealNodeKind::Xor | RealNodeKind::Implies => {
            expect_min_arity(node, index, 2)?;
            expect_boolean_args(node, index, nodes, poller)?;
            expect_sort(node, index, RealSort::Boolean)?;
        }
        RealNodeKind::Function(symbol_id) => {
            let symbol = symbol_entry(symbol_id, index, model)?;
            if symbol.argument_sorts.is_empty() {
                return Err(RealArtifactError::FunctionSymbolIsConstant {
                    node: index,
                    symbol: symbol_id,
                }
                .into());
            }
            if node.args.len() != symbol.argument_sorts.len() {
                return Err(RealArtifactError::ArgumentCount {
                    node: index,
                    kind: node.kind,
                    expected: symbol.argument_sorts.len(),
                    found: node.args.len(),
                }
                .into());
            }
            for (argument, expected) in node.args.iter().zip(symbol.argument_sorts.iter()) {
                poller.visit().map_err(ProducerFailure::Stopped)?;
                let found = nodes[table_index(*argument)].sort;
                if found != *expected {
                    return Err(RealArtifactError::ArgumentSort {
                        node: index,
                        argument: *argument,
                        expected: *expected,
                        found,
                    }
                    .into());
                }
            }
            expect_sort(node, index, symbol.result_sort)?;
        }
        RealNodeKind::Power => {
            expect_arity(node, index, 2)?;
        }
        RealNodeKind::AbsoluteValue
        | RealNodeKind::Floor
        | RealNodeKind::Ceiling
        | RealNodeKind::Round => {
            expect_arity(node, index, 1)?;
        }
    }
    Ok(())
}

/// The sort of one argument; arities are checked before any slot is read.
fn argument_sort(node: &RealNode, slot: usize, nodes: &[RealNode]) -> RealSort {
    nodes[table_index(node.args[slot])].sort
}

fn expect_arity(node: &RealNode, index: u32, expected: usize) -> Result<(), RealArtifactError> {
    if node.args.len() != expected {
        return Err(RealArtifactError::ArgumentCount {
            node: index,
            kind: node.kind,
            expected,
            found: node.args.len(),
        });
    }
    Ok(())
}

fn expect_min_arity(node: &RealNode, index: u32, minimum: usize) -> Result<(), RealArtifactError> {
    if node.args.len() < minimum {
        return Err(RealArtifactError::ArgumentCount {
            node: index,
            kind: node.kind,
            expected: minimum,
            found: node.args.len(),
        });
    }
    Ok(())
}

fn symbol_entry(
    symbol: u32,
    node: u32,
    model: &RealModel,
) -> Result<&RealSymbol, RealArtifactError> {
    model
        .symbols
        .get(table_index(symbol))
        .ok_or(RealArtifactError::UnknownSymbol { node, symbol })
}

fn expect_sort(node: &RealNode, index: u32, expected: RealSort) -> Result<(), RealArtifactError> {
    if node.sort != expected {
        return Err(RealArtifactError::ResultSort {
            node: index,
            expected,
            found: node.sort,
        });
    }
    Ok(())
}

fn expect_real_args(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    expect_sort_of(node, index, nodes, RealSort::Real, poller)
}

fn expect_int_args(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    expect_sort_of(node, index, nodes, RealSort::Int, poller)
}

fn expect_boolean_args(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    expect_sort_of(node, index, nodes, RealSort::Boolean, poller)
}

/// The one sort a numeric operator's arguments may all carry: Real or
/// Int. A mixed Int and Real argument without a conversion is a
/// malformed node, named at the first argument out of sort.
fn expect_numeric_args(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    poller: &mut Poller<'_>,
) -> ValidationResult<RealSort> {
    let first = argument_sort(node, 0, nodes);
    if !matches!(first, RealSort::Real | RealSort::Int) {
        return Err(RealArtifactError::ArgumentSort {
            node: index,
            argument: node.args[0],
            expected: RealSort::Real,
            found: first,
        }
        .into());
    }
    expect_sort_of(node, index, nodes, first, poller)?;
    Ok(first)
}

fn expect_sort_of(
    node: &RealNode,
    index: u32,
    nodes: &[RealNode],
    expected: RealSort,
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    for argument in &node.args {
        poller.visit().map_err(ProducerFailure::Stopped)?;
        let found = nodes[table_index(*argument)].sort;
        if found != expected {
            return Err(RealArtifactError::ArgumentSort {
                node: index,
                argument: *argument,
                expected,
                found,
            }
            .into());
        }
    }
    Ok(())
}

include!("real_eval_validate_model.rs");
