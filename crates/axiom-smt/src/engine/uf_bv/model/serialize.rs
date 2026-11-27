//! Model text for the library harness, re-read and re-evaluated against the original query.

use std::collections::{HashMap, HashSet};

use crate::certify::bv_eval::uf::UfModel;
use crate::certify::bv_eval::{BvSort, Value, Word};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrKind};
use crate::term::{Context, Declaration, Operator};

use super::super::query::scalar_sort;
use super::super::{Error, Source};
use super::{readback, zero};

fn quoted(name: &str, declaration: Declaration) -> Result<String, Error> {
    if name
        .chars()
        .any(|character| character == '|' || character == '\\' || character.is_control())
    {
        return Err(Error::InvalidModelSymbol(declaration));
    }
    Ok(format!("|{name}|"))
}

fn sort_text(sort: BvSort) -> Result<String, Error> {
    match sort {
        BvSort::Boolean => Ok("Bool".to_owned()),
        BvSort::BitVec { width } if width > 0 => Ok(format!("(_ BitVec {width})")),
        _ => Err(Error::InvalidModelValue(sort)),
    }
}

fn value_text(value: &Value, expected: BvSort) -> Result<String, Error> {
    match (value, expected) {
        (Value::Bool(value), BvSort::Boolean) => Ok(value.to_string()),
        (Value::Word(Word::Narrow { width, bits }), BvSort::BitVec { width: expected })
            if *width == expected && expected > 0 && bits.checked_shr(*width) == Some(0) =>
        {
            Ok(format!("(_ bv{bits} {width})"))
        }
        (Value::Word(Word::Wide { width, value }), BvSort::BitVec { width: expected })
            if *width == expected
                && *width >= u64::BITS
                && value >= &0
                && value.significant_bits() <= *width =>
        {
            Ok(format!("(_ bv{value} {width})"))
        }
        _ => Err(Error::InvalidModelValue(expected)),
    }
}

pub(crate) fn serialize_model(
    context: &Context,
    arena: &IrArena,
    source: &Source,
    model: &UfModel,
    original_declarations: &[Declaration],
    control: &CheckControl,
) -> Result<String, Error> {
    if model.values.len() != source.query.nodes.len()
        || model.functions.len() != source.query.signatures.len()
        || source.functions.len() != source.query.signatures.len()
    {
        return Err(Error::InvalidModelShape);
    }
    let mut constants = HashMap::new();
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
                let value = model
                    .values
                    .get(position)
                    .and_then(Option::as_ref)
                    .ok_or(Error::InvalidModel(declaration))?;
                if let Some(previous) = constants.insert(declaration, value) {
                    if previous != value {
                        return Err(Error::InvalidModel(declaration));
                    }
                }
            }
        }
    }
    let function_positions: HashMap<_, _> = source
        .functions
        .iter()
        .copied()
        .enumerate()
        .map(|(position, declaration)| (declaration, position))
        .collect();
    let mut declarations = HashSet::new();
    let mut names = HashSet::new();
    let mut output = String::from("(model\n");
    for &declaration in original_declarations {
        control.poll().map_err(Error::Stopped)?;
        if !declarations.insert(declaration) {
            return Err(Error::InvalidModel(declaration));
        }
        let signature = context.declaration(declaration)?;
        if !names.insert(signature.name) {
            return Err(Error::InvalidModelSymbol(declaration));
        }
        let name = quoted(signature.name, declaration)?;
        let arguments = signature
            .arguments
            .iter()
            .map(|&sort| scalar_sort(context, sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = scalar_sort(context, signature.result)?;
        output.push_str("  (define-fun ");
        output.push_str(&name);
        output.push_str(" (");
        for (position, &sort) in arguments.iter().enumerate() {
            control.poll().map_err(Error::Stopped)?;
            if position > 0 {
                output.push(' ');
            }
            output.push_str(&format!("(model_arg_{position} {})", sort_text(sort)?));
        }
        output.push_str(") ");
        output.push_str(&sort_text(result)?);
        output.push(' ');
        if arguments.is_empty() {
            let default = zero(result)?;
            output.push_str(&value_text(
                constants.get(&declaration).copied().unwrap_or(&default),
                result,
            )?);
        } else if let Some(&position) = function_positions.get(&declaration) {
            let query_signature = &source.query.signatures[position];
            if query_signature.arguments != arguments || query_signature.result != result {
                return Err(Error::InvalidModel(declaration));
            }
            let interpretation = &model.functions[position];
            let default = value_text(&interpretation.default, result)?;
            let mut seen = HashMap::new();
            let mut rows = std::collections::BTreeMap::new();
            for row in &interpretation.rows {
                control.poll().map_err(Error::Stopped)?;
                if row.arguments.len() != arguments.len() {
                    return Err(Error::InvalidModel(declaration));
                }
                if let Some(previous) = seen.insert(&row.arguments, &row.result) {
                    if previous != &row.result {
                        return Err(Error::InvalidModel(declaration));
                    }
                    continue;
                }
                let mut condition = String::new();
                if arguments.len() > 1 {
                    condition.push_str("(and ");
                }
                for (position, (value, &sort)) in row.arguments.iter().zip(&arguments).enumerate() {
                    control.poll().map_err(Error::Stopped)?;
                    if position > 0 {
                        condition.push(' ');
                    }
                    condition.push_str(&format!(
                        "(= model_arg_{position} {})",
                        value_text(value, sort)?
                    ));
                }
                if arguments.len() > 1 {
                    condition.push(')');
                }
                rows.insert(condition, value_text(&row.result, result)?);
            }
            for (condition, result) in &rows {
                control.poll().map_err(Error::Stopped)?;
                output.push_str("(ite ");
                output.push_str(condition);
                output.push(' ');
                output.push_str(result);
                output.push(' ');
            }
            output.push_str(&default);
            output.extend(std::iter::repeat_n(')', rows.len()));
        } else {
            output.push_str(&value_text(&zero(result)?, result)?);
        }
        output.push_str(")\n");
    }
    output.push_str(")\n");
    control.poll().map_err(Error::Stopped)?;
    readback::check_text(
        context,
        arena,
        source,
        model,
        original_declarations,
        &output,
        control,
    )?;
    Ok(output)
}
