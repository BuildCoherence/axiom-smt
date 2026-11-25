use std::collections::{HashMap, HashSet};

use crate::certify::bv_eval::uf::{evaluate_original, UfInterpretation, UfModel, UfRow};
use crate::certify::bv_eval::{BvSort, Value, Word};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrKind};
use crate::reader::{FormReader, Items, Node, NodeKind, ReadOutcome, TokenKind};
use crate::term::{Context, Declaration, Operator};

use super::super::query::scalar_sort;
use super::super::{Error, Source};

struct Definition {
    arguments: Vec<BvSort>,
    result: BvSort,
    interpretation: UfInterpretation,
}

fn atom(node: Node<'_>) -> Result<&str, Error> {
    match node.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Ok(token.text())
        }
        _ => Err(Error::InvalidModelShape),
    }
}

fn unquoted(node: Node<'_>) -> Result<&str, Error> {
    match node.kind() {
        NodeKind::Atom(token)
            if matches!(token.kind(), TokenKind::SimpleSymbol | TokenKind::Reserved) =>
        {
            Ok(token.text())
        }
        _ => Err(Error::InvalidModelShape),
    }
}

fn is_head(node: Node<'_>, expected: &str) -> bool {
    unquoted(node).is_ok_and(|text| text == expected)
}

fn numeral(node: Node<'_>) -> Result<u32, Error> {
    match node.kind() {
        NodeKind::Atom(token) if token.kind() == TokenKind::Numeral => {
            token.text().parse().map_err(|_| Error::InvalidModelShape)
        }
        _ => Err(Error::InvalidModelShape),
    }
}

fn list(node: Node<'_>) -> Result<Items<'_>, Error> {
    match node.kind() {
        NodeKind::List(items) => Ok(items),
        NodeKind::Atom(_) => Err(Error::InvalidModelShape),
    }
}

fn form<'a>(node: Node<'a>, head: &str, length: usize) -> Result<Items<'a>, Error> {
    let items = list(node)?;
    if items.len() != length || !is_head(items.get(0), head) {
        return Err(Error::InvalidModelShape);
    }
    Ok(items)
}

fn sort(node: Node<'_>) -> Result<BvSort, Error> {
    if is_head(node, "Bool") {
        return Ok(BvSort::Boolean);
    }
    let items = form(node, "_", 3)?;
    if !is_head(items.get(1), "BitVec") {
        return Err(Error::InvalidModelShape);
    }
    let width = numeral(items.get(2))?;
    if width == 0 {
        return Err(Error::InvalidModelShape);
    }
    Ok(BvSort::BitVec { width })
}

fn value(node: Node<'_>, expected: BvSort, control: &CheckControl) -> Result<Value, Error> {
    match expected {
        BvSort::Boolean => match unquoted(node)? {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            _ => Err(Error::InvalidModelValue(expected)),
        },
        BvSort::BitVec { width } => {
            let items = form(node, "_", 3)?;
            let number = unquoted(items.get(1))?
                .strip_prefix("bv")
                .ok_or(Error::InvalidModelValue(expected))?;
            let actual = numeral(items.get(2))?;
            if actual != width || number.is_empty() {
                return Err(Error::InvalidModelValue(expected));
            }
            let mut integer = rug::Integer::new();
            for chunk in number
                .as_bytes()
                .chunks(crate::certify::bv_eval::uf::POLL_INTERVAL)
            {
                control.poll().map_err(Error::Stopped)?;
                if !chunk.iter().all(u8::is_ascii_digit) {
                    return Err(Error::InvalidModelValue(expected));
                }
                let digits =
                    std::str::from_utf8(chunk).map_err(|_| Error::InvalidModelValue(expected))?;
                let part = rug::Integer::from_str_radix(digits, 10)
                    .map_err(|_| Error::InvalidModelValue(expected))?;
                let exponent = u32::try_from(chunk.len()).map_err(|_| Error::IdentitySpace)?;
                integer *= rug::Integer::from(rug::Integer::u_pow_u(10, exponent));
                integer += part;
            }
            let number = integer;
            Word::try_from_int(width, number)
                .map(Value::Word)
                .map_err(|_| Error::InvalidModelValue(expected))
        }
    }
}

fn row_arguments(
    condition: Node<'_>,
    names: &HashMap<String, usize>,
    sorts: &[BvSort],
    control: &CheckControl,
) -> Result<Vec<Value>, Error> {
    let conditions = if names.len() == 1 {
        vec![condition]
    } else {
        form(
            condition,
            "and",
            names.len().checked_add(1).ok_or(Error::IdentitySpace)?,
        )?
        .iter()
        .skip(1)
        .collect()
    };
    let mut arguments = vec![None; names.len()];
    for condition in conditions {
        control.poll().map_err(Error::Stopped)?;
        let equality = form(condition, "=", 3)?;
        let name = atom(equality.get(1))?;
        let position = names.get(name).copied().ok_or(Error::InvalidModelShape)?;
        if arguments[position].is_some() {
            return Err(Error::InvalidModelShape);
        }
        arguments[position] = Some(value(equality.get(2), sorts[position], control)?);
    }
    arguments
        .into_iter()
        .map(|argument| argument.ok_or(Error::InvalidModelShape))
        .collect()
}

fn definition(node: Node<'_>, control: &CheckControl) -> Result<(String, Definition), Error> {
    let items = form(node, "define-fun", 5)?;
    let name = atom(items.get(1))?.to_owned();
    let parameters = list(items.get(2))?;
    let mut names = HashMap::new();
    let mut arguments = Vec::new();
    for parameter in parameters.iter() {
        control.poll().map_err(Error::Stopped)?;
        let parameter = list(parameter)?;
        if parameter.len() != 2 {
            return Err(Error::InvalidModelShape);
        }
        let name = atom(parameter.get(0))?.to_owned();
        if names.insert(name, arguments.len()).is_some() {
            return Err(Error::InvalidModelShape);
        }
        arguments.push(sort(parameter.get(1))?);
    }
    let result = sort(items.get(3))?;
    let mut body = items.get(4);
    let mut rows = Vec::new();
    while let NodeKind::List(items) = body.kind() {
        if !items.first().is_some_and(|head| is_head(head, "ite")) {
            break;
        }
        control.poll().map_err(Error::Stopped)?;
        if items.len() != 4 || arguments.is_empty() {
            return Err(Error::InvalidModelShape);
        }
        rows.push(UfRow {
            arguments: row_arguments(items.get(1), &names, &arguments, control)?,
            result: value(items.get(2), result, control)?,
        });
        body = items.get(3);
    }
    let default = value(body, result, control)?;
    Ok((
        name,
        Definition {
            arguments,
            result,
            interpretation: UfInterpretation { rows, default },
        },
    ))
}

fn advance(
    reader: &mut FormReader,
    text: &str,
    position: &mut usize,
    control: &CheckControl,
) -> Result<ReadOutcome<()>, Error> {
    loop {
        control.poll().map_err(Error::Stopped)?;
        let end = position
            .saturating_add(crate::certify::bv_eval::uf::POLL_INTERVAL)
            .min(text.len());
        if *position < end {
            reader
                .feed(&text.as_bytes()[*position..end])
                .map_err(|_| Error::InvalidModelShape)?;
            *position = end;
        }
        if end == text.len() {
            reader.finish();
        }
        match reader.advance().map_err(|_| Error::InvalidModelShape)? {
            ReadOutcome::NeedMore => continue,
            outcome => return Ok(outcome),
        }
    }
}

fn definitions(text: &str, control: &CheckControl) -> Result<HashMap<String, Definition>, Error> {
    let mut reader = FormReader::new("model.smt2");
    let mut position = 0;
    if !matches!(
        advance(&mut reader, text, &mut position, control)?,
        ReadOutcome::Item(())
    ) {
        return Err(Error::InvalidModelShape);
    }
    let items = list(reader.form().ok_or(Error::InvalidModelShape)?)?;
    if items.first().is_none_or(|head| !is_head(head, "model")) {
        return Err(Error::InvalidModelShape);
    }
    let mut definitions = HashMap::new();
    for node in items.iter().skip(1) {
        control.poll().map_err(Error::Stopped)?;
        let (name, definition) = definition(node, control)?;
        if definitions.insert(name, definition).is_some() {
            return Err(Error::InvalidModelShape);
        }
    }
    if !matches!(
        advance(&mut reader, text, &mut position, control)?,
        ReadOutcome::Eof
    ) {
        return Err(Error::InvalidModelShape);
    }
    Ok(definitions)
}

fn parse(
    context: &Context,
    arena: &IrArena,
    source: &Source,
    declarations: &[Declaration],
    text: &str,
    control: &CheckControl,
) -> Result<UfModel, Error> {
    let mut definitions = definitions(text, control)?;
    let mut constants = HashMap::new();
    let mut functions = HashMap::new();
    let mut seen = HashSet::new();
    for &declaration in declarations {
        control.poll().map_err(Error::Stopped)?;
        if !seen.insert(declaration) {
            return Err(Error::InvalidModel(declaration));
        }
        let signature = context.declaration(declaration)?;
        let definition = definitions
            .remove(signature.name)
            .ok_or(Error::InvalidModel(declaration))?;
        let arguments = signature
            .arguments
            .iter()
            .map(|&sort| scalar_sort(context, sort))
            .collect::<Result<Vec<_>, _>>()?;
        if definition.arguments != arguments
            || definition.result != scalar_sort(context, signature.result)?
        {
            return Err(Error::InvalidModel(declaration));
        }
        if arguments.is_empty() {
            constants.insert(declaration, definition.interpretation.default);
        } else {
            functions.insert(declaration, definition.interpretation);
        }
    }
    if !definitions.is_empty() {
        return Err(Error::InvalidModelShape);
    }
    let mut values = vec![None; source.query.nodes.len()];
    for &original in &source.originals {
        control.poll().map_err(Error::Stopped)?;
        let view = arena.view(original)?;
        if let IrKind::Ground(Operator::Apply(declaration)) = view.kind {
            if view.arguments().len() == 0 {
                let position = usize::try_from(
                    *source
                        .positions
                        .get(&original)
                        .ok_or(Error::MissingNode(original))?,
                )
                .map_err(|_| Error::IdentitySpace)?;
                values[position] = Some(
                    constants
                        .get(&declaration)
                        .ok_or(Error::InvalidModel(declaration))?
                        .clone(),
                );
            }
        }
    }
    let functions = source
        .functions
        .iter()
        .map(|declaration| {
            functions
                .remove(declaration)
                .ok_or(Error::InvalidModel(*declaration))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(UfModel { values, functions })
}

pub(super) fn check_text(
    context: &Context,
    arena: &IrArena,
    source: &Source,
    original: &UfModel,
    declarations: &[Declaration],
    text: &str,
    control: &CheckControl,
) -> Result<(), Error> {
    let reread = parse(context, arena, source, declarations, text, control)?;
    let expected = evaluate_original(&source.query, original, control, usize::MAX)?;
    let actual = evaluate_original(&source.query, &reread, control, usize::MAX)?;
    if actual != expected {
        return Err(Error::ModelValuesDiffer);
    }
    Ok(())
}

mod tests;
