use super::*;
use crate::engine::quantified::conflict::{Interpretation, Model, State, Value};

#[derive(Debug, Default)]
struct Values {
    classes: HashMap<Value, Sort>,
    numbers: HashMap<Value, Rational>,
    numbers_by_value: HashMap<(Sort, Rational), Value>,
}

#[derive(Debug, Default)]
struct Arithmetic {
    operations: HashMap<Declaration, Op>,
    values: std::cell::RefCell<Values>,
}

fn numeric_value(
    operations: &HashMap<Declaration, Op>,
    formula: &Formula,
    leaf: &impl Fn(&Formula) -> Result<Option<Rational>, Incomplete>,
    control: &CheckControl,
    depth: usize,
) -> Result<Option<Rational>, Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    if depth >= MAX_DEPTH {
        return Ok(None);
    }
    if let Formula::Ground {
        operator: Operator::Apply(d),
        arguments,
        ..
    } = formula
    {
        if let Some(op @ (Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Abs)) = operations.get(d) {
            let mut values = Vec::new();
            for argument in arguments {
                let Some(value) = numeric_value(operations, argument, leaf, control, depth + 1)?
                else {
                    return Ok(None);
                };
                values.try_reserve(1).map_err(|_| stopped_memory(control))?;
                values.push(value);
            }
            let mut values = values.into_iter();
            let Some(mut result) = values.next() else {
                return Ok(None);
            };
            if arguments.len() == 1 {
                return Ok(Some(match op {
                    Op::Sub => -result,
                    Op::Abs => result.abs(),
                    _ => result,
                }));
            }
            for value in values {
                control.poll().map_err(Incomplete::Stopped)?;
                match op {
                    Op::Add => result += value,
                    Op::Sub => result -= value,
                    Op::Mul => result *= value,
                    Op::Div if value != 0 => result /= value,
                    _ => return Ok(None),
                }
            }
            return Ok(Some(result));
        }
    }
    leaf(formula)
}

impl Arithmetic {
    fn intern(
        &self,
        sort: Sort,
        number: Rational,
        control: &CheckControl,
    ) -> Result<Value, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let mut values = self.values.borrow_mut();
        if let Some(&value) = values.numbers_by_value.get(&(sort, number.clone())) {
            return Ok(value);
        }
        let value =
            Value::Class(u32::try_from(values.classes.len()).map_err(|_| stopped_memory(control))?);
        values
            .classes
            .try_reserve(1)
            .map_err(|_| stopped_memory(control))?;
        values
            .numbers
            .try_reserve(1)
            .map_err(|_| stopped_memory(control))?;
        values
            .numbers_by_value
            .try_reserve(1)
            .map_err(|_| stopped_memory(control))?;
        values.classes.insert(value, sort);
        values.numbers.insert(value, number.clone());
        values.numbers_by_value.insert((sort, number), value);
        Ok(value)
    }

    fn numeric(
        &self,
        model: &Model,
        formula: &Formula,
        state: &State,
        control: &CheckControl,
        depth: usize,
    ) -> Result<Option<Rational>, Incomplete> {
        numeric_value(
            &self.operations,
            formula,
            &|formula| {
                Ok(model
                    .eval(formula, state, control)?
                    .and_then(|value| self.values.borrow().numbers.get(&value).cloned()))
            },
            control,
            depth,
        )
    }
}

fn stopped_memory(control: &CheckControl) -> Incomplete {
    Incomplete::Stopped(
        control
            .exhaust(crate::check_control::ResourceKind::Memory)
            .expect_err("allocation failure stops the check"),
    )
}

impl Interpretation for Arithmetic {
    fn handles(&self, declaration: Declaration) -> bool {
        self.operations.contains_key(&declaration)
    }

    fn equal(&self, a: Value, b: Value) -> Option<bool> {
        let values = self.values.borrow();
        if values.classes.get(&a)? != values.classes.get(&b)? {
            return None;
        }
        Some(a == b)
    }

    fn eval(
        &self,
        model: &Model,
        formula: &Formula,
        state: &State,
        control: &CheckControl,
    ) -> Result<Option<Value>, Incomplete> {
        let Formula::Ground {
            operator: Operator::Apply(d),
            arguments,
            sort,
        } = formula
        else {
            return Ok(None);
        };
        let Some(op) = self.operations.get(d) else {
            return Ok(None);
        };
        if matches!(op, Op::Lt | Op::Leq | Op::Gt | Op::Geq) {
            let mut previous = None;
            for argument in arguments {
                let Some(value) = self.numeric(model, argument, state, control, 0)? else {
                    return Ok(None);
                };
                if let Some(a) = previous {
                    let holds = match op {
                        Op::Lt => a < value,
                        Op::Leq => a <= value,
                        Op::Gt => a > value,
                        _ => a >= value,
                    };
                    if !holds {
                        return Ok(Some(Value::Bool(false)));
                    }
                }
                previous = Some(value);
            }
            return Ok(Some(Value::Bool(true)));
        }
        if matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Abs) {
            return match self.numeric(model, formula, state, control, 0)? {
                Some(number) => Ok(Some(self.intern(*sort, number, control)?)),
                None => Ok(None),
            };
        }
        Ok(None)
    }
}

struct Observations<'a> {
    transport: &'a Transport,
    query: &'a Ground,
    model: &'a ScriptModel,
    classes: HashMap<(Sort, String), Value>,
    arithmetic: Arithmetic,
    control: &'a CheckControl,
}

impl Observations<'_> {
    fn value(&mut self, formula: &Formula) -> Result<Option<Value>, String> {
        self.control.poll().map_err(|e| format!("{e:?}"))?;
        if let Formula::Ground {
            operator: Operator::BoolConst(value),
            ..
        } = formula
        {
            return Ok(Some(Value::Bool(*value)));
        }
        let sort = match formula {
            Formula::Ground { sort, .. } | Formula::Witness { sort, .. } => *sort,
            _ => return Ok(None),
        };
        let text = self.query.term_value(formula, self.model);
        if self.transport.ty(sort)? == Ty::Boolean {
            return Ok(match text {
                Some("true") => Some(Value::Bool(true)),
                Some("false") => Some(Value::Bool(false)),
                _ => None,
            });
        }
        let number = if matches!(self.transport.ty(sort)?, Ty::Integer | Ty::Real) {
            let number = numeric_value(
                &self.arithmetic.operations,
                formula,
                &|formula| {
                    if let Formula::Ground {
                        operator: Operator::Apply(d),
                        ..
                    } = formula
                    {
                        if let Some(Meaning::Number(value, _)) = self.transport.meanings.get(d) {
                            return Ok(Some(value.clone()));
                        }
                    }
                    Ok(self
                        .query
                        .term_value(formula, self.model)
                        .and_then(|text| parse_number(text).ok()))
                },
                self.control,
                0,
            )
            .map_err(|e| format!("{e:?}"))?;
            let Some(number) = number else {
                return Ok(None);
            };
            Some(number)
        } else {
            if text.is_none() {
                return Ok(None);
            }
            None
        };
        let key = (
            sort,
            number
                .as_ref()
                .map_or_else(|| text.unwrap_or_default().to_owned(), ToString::to_string),
        );
        if let Some(value) = self.classes.get(&key) {
            return Ok(Some(*value));
        }
        let value =
            Value::Class(u32::try_from(self.classes.len()).map_err(|_| "model class count")?);
        self.classes
            .try_reserve(1)
            .map_err(|_| memory_stop(self.control))?;
        self.classes.insert(key, value);
        let values = self.arithmetic.values.get_mut();
        values
            .classes
            .try_reserve(1)
            .map_err(|_| memory_stop(self.control))?;
        values.classes.insert(value, sort);
        if let Some(number) = number {
            values
                .numbers
                .try_reserve(1)
                .map_err(|_| memory_stop(self.control))?;
            values
                .numbers_by_value
                .try_reserve(1)
                .map_err(|_| memory_stop(self.control))?;
            values.numbers.insert(value, number.clone());
            values.numbers_by_value.insert((sort, number), value);
        }
        Ok(Some(value))
    }
}

pub(super) fn saved_model(
    transport: &Transport,
    lowering: &Lowering,
    query: &Ground,
    model: &ScriptModel,
    probes: &[Formula],
    control: &CheckControl,
) -> Result<Model, String> {
    let mut observations = Observations {
        transport,
        query,
        model,
        control,
        classes: HashMap::new(),
        arithmetic: Arithmetic::default(),
    };
    for (&d, meaning) in &transport.meanings {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if let Meaning::Operation(op, _, _) = meaning {
            observations
                .arithmetic
                .operations
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            observations.arithmetic.operations.insert(d, *op);
        }
    }
    let mut applications = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut pending = collected(
        lowering
            .roots()
            .iter()
            .chain(lowering.lemmas())
            .chain(probes)
            .rev(),
        control,
    )?;
    while let Some(formula) = pending.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if seen.contains(formula) {
            continue;
        }
        seen.try_reserve(1).map_err(|_| memory_stop(control))?;
        seen.insert(formula);
        if let Formula::Ground { arguments, .. } = formula {
            reserve(&mut pending, arguments.len(), control)?;
            pending.extend(arguments.iter().rev());
        }
        let Formula::Ground {
            operator: Operator::Apply(d),
            arguments,
            ..
        } = formula
        else {
            continue;
        };
        let Some(value) = observations.value(formula)? else {
            continue;
        };
        let mut args = Vec::new();
        for arg in arguments {
            let Some(value) = observations.value(arg)? else {
                break;
            };
            reserve(&mut args, 1, control)?;
            args.push(value);
        }
        if args.len() == arguments.len() {
            reserve(&mut applications, 1, control)?;
            applications.push((*d, args, value));
        }
    }
    let mut witnesses = Vec::new();
    for (symbol, &sort) in lowering.witness_sorts().iter().enumerate() {
        reserve(&mut witnesses, 1, control)?;
        witnesses.push(observations.value(&Formula::Witness {
            symbol: symbol as u32,
            sort,
        })?);
    }
    let mut atoms = Vec::new();
    for index in 0..lowering.atom_count() {
        reserve(&mut atoms, 1, control)?;
        atoms.push(match query.value(&format!("q{index}"), model) {
            Some("true") => Some(Value::Bool(true)),
            Some("false") => Some(Value::Bool(false)),
            _ => None,
        });
    }
    Model::observed(
        applications,
        witnesses,
        atoms,
        Box::new(observations.arithmetic),
        control,
    )
    .map_err(|e| format!("{e:?}"))
}

#[cfg(test)]
mod tests;
