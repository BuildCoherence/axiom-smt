fn validate_model(model: &RealModel, poller: &mut Poller<'_>) -> Result<(), RealEvaluation> {
    if model.symbol_values.len() != model.symbols.len()
        || model.interpretations.len() != model.symbols.len()
    {
        return Err(RealEvaluation::Rejected(
            RealArtifactError::ModelEntryCount {
                expected_symbols: model.symbols.len(),
                found: model.symbol_values.len(),
            },
        ));
    }
    for (index, value) in model.values.iter().enumerate() {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        if let RealEvalValue::Real(rational) = value {
            check_rational(rational, RealValueSite::ModelValue(index as u32))
                .map_err(RealEvaluation::Rejected)?;
        }
    }
    for (symbol, value) in model.symbol_values.iter().enumerate() {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        if let Some(index) = value {
            let value = value_entry(*index, model).map_err(RealEvaluation::Rejected)?;
            if value.sort() != model.symbols[symbol].result_sort {
                return Err(RealEvaluation::Rejected(
                    RealArtifactError::SymbolValueSort {
                        symbol: symbol as u32,
                        expected: model.symbols[symbol].result_sort,
                        found: value.sort(),
                    },
                ));
            }
        }
    }
    for (symbol, symbol_definition) in model.symbols.iter().enumerate() {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        let is_function = !symbol_definition.argument_sorts.is_empty();
        let interpretation = &model.interpretations[symbol];
        match (is_function, interpretation) {
            (true, None) => {
                return Err(RealEvaluation::Rejected(
                    RealArtifactError::MissingInterpretation {
                        symbol: symbol as u32,
                    },
                ));
            }
            (false, Some(_)) => {
                return Err(RealEvaluation::Rejected(
                    RealArtifactError::UnexpectedInterpretation {
                        symbol: symbol as u32,
                    },
                ));
            }
            (true, Some(interpretation)) => {
                check_interpretation_rows(
                    symbol as u32,
                    interpretation,
                    &symbol_definition.argument_sorts,
                    symbol_definition.result_sort,
                    model,
                    poller,
                )
                .map_err(validation_outcome)?;
            }
            (false, None) => {}
        }
    }
    for (at, exceptional) in model.exceptional.iter().enumerate() {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        for earlier in &model.exceptional[..at] {
            poller.visit().map_err(RealEvaluation::Stopped)?;
            if earlier.operator == exceptional.operator {
                return Err(RealEvaluation::Rejected(
                    RealArtifactError::DuplicateExceptional {
                        at: at as u32,
                        operator: exceptional.operator,
                    },
                ));
            }
        }
        check_exceptional_rows(at as u32, exceptional, model, poller)
            .map_err(validation_outcome)?;
    }
    Ok(())
}

fn value_entry(index: u32, model: &RealModel) -> Result<&RealEvalValue, RealArtifactError> {
    model
        .values
        .get(table_index(index))
        .ok_or(RealArtifactError::UnknownValue { index })
}

fn check_rational(value: &RealRational, site: RealValueSite) -> Result<(), RealArtifactError> {
    if value.denominator().is_zero() {
        return Err(RealArtifactError::MalformedRational {
            site,
            defect: RealRationalDefect::ZeroDenominator,
        });
    }
    if value.denominator().is_negative() {
        return Err(RealArtifactError::MalformedRational {
            site,
            defect: RealRationalDefect::NegativeDenominator,
        });
    }
    if value.numerator().is_zero() && !value.denominator().eq(&Integer::from(1)) {
        return Err(RealArtifactError::MalformedRational {
            site,
            defect: RealRationalDefect::NonCanonicalZero,
        });
    }
    if !value.numerator().is_zero()
        && !value
            .numerator()
            .clone()
            .abs()
            .gcd(value.denominator())
            .eq(&Integer::from(1))
    {
        return Err(RealArtifactError::MalformedRational {
            site,
            defect: RealRationalDefect::NonReduced,
        });
    }
    Ok(())
}

fn check_interpretation_rows(
    symbol: u32,
    interpretation: &RealFunctionInterpretation,
    argument_sorts: &[RealSort],
    result_sort: RealSort,
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    for (row, row_definition) in interpretation.rows.iter().enumerate() {
        poller.visit().map_err(ProducerFailure::Stopped)?;
        if row_definition.arguments.len() != argument_sorts.len() {
            return Err(RealArtifactError::InterpretationArity {
                symbol,
                row: row as u32,
                expected: argument_sorts.len(),
                found: row_definition.arguments.len(),
            }
            .into());
        }
        for (slot, argument) in row_definition.arguments.iter().enumerate() {
            poller.visit().map_err(ProducerFailure::Stopped)?;
            let found = value_entry(*argument, model)?.sort();
            let expected = argument_sorts[slot];
            if found != expected {
                return Err(RealArtifactError::InterpretationArgumentSort {
                    symbol,
                    row: row as u32,
                    slot,
                    expected,
                    found,
                }
                .into());
            }
        }
        check_result_sort(
            symbol,
            RealResultSite::Row(row as u32),
            row_definition.result,
            result_sort,
            model,
        )?;
    }
    check_result_sort(
        symbol,
        RealResultSite::Default,
        interpretation.default,
        result_sort,
        model,
    )?;
    for (row, row_definition) in interpretation.rows.iter().enumerate() {
        for (earlier, earlier_definition) in interpretation.rows[..row].iter().enumerate() {
            poller.visit().map_err(ProducerFailure::Stopped)?;
            if same_arguments(row_definition, earlier_definition, model, poller)? {
                if value_entry(row_definition.result, model)?
                    == value_entry(earlier_definition.result, model)?
                {
                    return Err(RealArtifactError::DuplicateRow {
                        symbol,
                        row: row as u32,
                        duplicate_of: earlier as u32,
                    }
                    .into());
                }
                return Err(RealArtifactError::ConflictingRow {
                    symbol,
                    row: row as u32,
                    conflict_with: earlier as u32,
                }
                .into());
            }
        }
    }
    Ok(())
}

fn check_result_sort(
    symbol: u32,
    site: RealResultSite,
    result: u32,
    expected: RealSort,
    model: &RealModel,
) -> Result<(), RealArtifactError> {
    let found = value_entry(result, model)?.sort();
    if found != expected {
        return Err(RealArtifactError::InterpretationResultSort {
            symbol,
            site,
            expected,
            found,
        });
    }
    Ok(())
}

fn check_exceptional_rows(
    at: u32,
    exceptional: &RealExceptionalInterpretation,
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> ValidationResult<()> {
    let sort = exceptional.operator.sort();
    for (row, row_definition) in exceptional.rows.iter().enumerate() {
        poller.visit().map_err(ProducerFailure::Stopped)?;
        if row_definition.arguments.len() != 1 {
            return Err(RealArtifactError::ExceptionalArity {
                at,
                row: row as u32,
                found: row_definition.arguments.len(),
            }
            .into());
        }
        let found = value_entry(row_definition.arguments[0], model)?.sort();
        if found != sort {
            return Err(RealArtifactError::ExceptionalArgumentSort {
                at,
                row: row as u32,
                found,
            }
            .into());
        }
        let result = value_entry(row_definition.result, model)?;
        if result.sort() != sort {
            return Err(RealArtifactError::ExceptionalResultSort {
                at,
                site: RealResultSite::Row(row as u32),
                found: result.sort(),
            }
            .into());
        }
    }
    let result = value_entry(exceptional.default, model)?;
    if result.sort() != sort {
        return Err(RealArtifactError::ExceptionalResultSort {
            at,
            site: RealResultSite::Default,
            found: result.sort(),
        }
        .into());
    }
    for (row, row_definition) in exceptional.rows.iter().enumerate() {
        for (earlier, earlier_definition) in exceptional.rows[..row].iter().enumerate() {
            poller.visit().map_err(ProducerFailure::Stopped)?;
            if same_arguments(row_definition, earlier_definition, model, poller)? {
                if value_entry(row_definition.result, model)?
                    == value_entry(earlier_definition.result, model)?
                {
                    return Err(RealArtifactError::DuplicateExceptionalRow {
                        at,
                        row: row as u32,
                        duplicate_of: earlier as u32,
                    }
                    .into());
                }
                return Err(RealArtifactError::ConflictingExceptionalRow {
                    at,
                    row: row as u32,
                    conflict_with: earlier as u32,
                }
                .into());
            }
        }
    }
    Ok(())
}

/// Two rows name the same argument tuple when their argument values are
/// equal as values, whatever the terms that produced them.
fn same_arguments(
    left: &RealFunctionRow,
    right: &RealFunctionRow,
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> ValidationResult<bool> {
    if left.arguments.len() != right.arguments.len() {
        return Ok(false);
    }
    for (left_argument, right_argument) in left.arguments.iter().zip(right.arguments.iter()) {
        poller.visit().map_err(ProducerFailure::Stopped)?;
        if model.values[table_index(*left_argument)] != model.values[table_index(*right_argument)] {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
#[path = "real_eval_validate_poll_tests.rs"]
mod poll_tests;
