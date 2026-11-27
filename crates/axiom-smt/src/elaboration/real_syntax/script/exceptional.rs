//! Printable total interpretations of the arithmetic operators at a zero divisor.

use rug::Rational;

use crate::certify::real_eval::{RealEvalValue, RealExceptionalOperator as Operator, RealModel};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ExceptionalModel {
    operator: &'static str,
    sort: &'static str,
    rows: Vec<(Rational, Rational)>,
    default: Rational,
}

impl ExceptionalModel {
    pub(super) fn read(model: &RealModel) -> Result<Vec<Self>, String> {
        model
            .exceptional
            .iter()
            .map(|table| {
                let (operator, sort) = match table.operator {
                    Operator::Division => ("/", "Real"),
                    Operator::IntegerDivision => ("div", "Int"),
                    Operator::IntegerModulus => ("mod", "Int"),
                };
                let value = |index: u32| match model.values.get(index as usize) {
                    Some(RealEvalValue::Int(value)) if sort == "Int" => {
                        Ok(Rational::from(value.clone()))
                    }
                    Some(RealEvalValue::Real(value)) if sort == "Real" => Ok(Rational::from((
                        value.numerator().clone(),
                        value.denominator().clone(),
                    ))),
                    _ => Err("an exceptional interpretation has an ill-sorted value".to_owned()),
                };
                let rows = table
                    .rows
                    .iter()
                    .map(|row| {
                        let [key] = row.arguments.as_ref() else {
                            return Err(
                                "an exceptional interpretation has a non-unary row".to_owned()
                            );
                        };
                        Ok((value(*key)?, value(row.result)?))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(Self {
                    operator,
                    sort,
                    rows,
                    default: value(table.default)?,
                })
            })
            .collect()
    }

    pub(crate) fn at_zero(
        tables: &mut Vec<Self>,
        operator: &str,
        numerator: &Rational,
    ) -> Option<Rational> {
        let (operator, sort) = match operator {
            "/" => ("/", "Real"),
            "div" => ("div", "Int"),
            "mod" => ("mod", "Int"),
            _ => return None,
        };
        let index = tables
            .iter()
            .position(|table| table.operator == operator)
            .unwrap_or_else(|| {
                // An operation omitted by the arithmetic abstraction still needs a total model.
                tables.push(Self {
                    operator,
                    sort,
                    rows: Vec::new(),
                    default: Rational::new(),
                });
                tables.len() - 1
            });
        let table = &tables[index];
        Some(
            table
                .rows
                .iter()
                .find(|(key, _)| key == numerator)
                .map(|(_, value)| value)
                .unwrap_or(&table.default)
                .clone(),
        )
    }

    pub(crate) fn definition(&self) -> String {
        let text = |value: &Rational| {
            if self.sort == "Int" {
                super::integer(value.numer())
            } else {
                super::real(&crate::certify::real_eval::RealRational::from_parts(
                    value.numer().clone(),
                    value.denom().clone(),
                ))
            }
        };
        let mut body = String::new();
        for (key, value) in &self.rows {
            body.push_str(&format!("(ite (= x!0 {}) {} ", text(key), text(value)));
        }
        body.push_str(&text(&self.default));
        body.push_str(&")".repeat(self.rows.len()));
        format!(
            "(define-fun {} ((x!0 {}) (x!1 {})) {} {body})",
            self.operator, self.sort, self.sort, self.sort
        )
    }
}
