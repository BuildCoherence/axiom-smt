use super::*;

impl Instances {
    fn project_word(
        &mut self,
        snapshot: &mut QuerySnapshot,
        value: &Formula,
        result: Sort,
        kind: O,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        let Some(argument) = formula_sort(value) else {
            return Ok(None);
        };
        if !self.word_visit(snapshot, argument, control)?
            || !self.word_visit(snapshot, result, control)?
        {
            return Ok(None);
        }
        let key = (kind, argument);
        let operator = if let Some(&operator) = self.operations.get(&key) {
            let Operator::BitVector(operation) = operator else {
                return Err(Incomplete::Originals);
            };
            let descriptor = snapshot
                .bit_vector_descriptor(operation)
                .ok_or(Incomplete::Originals)?;
            if descriptor.result != result || descriptor.arguments.as_slice() != [argument] {
                return Err(Incomplete::Originals);
            }
            operator
        } else {
            let operator = snapshot
                .extend_bit_vector_projection(argument, result, kind)
                .map_err(|_| Incomplete::Originals)?;
            self.operations
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            self.operations.insert(key, operator);
            operator
        };
        self.apply_operator(operator, result, &[value], control)
            .map(Some)
    }

    pub(super) fn projection_path(
        &mut self,
        snapshot: &mut QuerySnapshot,
        kind: O,
        arguments: &[Formula],
        target: &Formula,
        control: &CheckControl,
    ) -> Result<Option<(usize, Formula)>, Incomplete> {
        match (kind, arguments) {
            (O::Extract(_, low), [argument]) => {
                let Some(sort) = formula_sort(argument) else {
                    return Ok(None);
                };
                let Some(width) = snapshot.bit_vector_width(sort) else {
                    return Ok(None);
                };
                let Some(target_width) =
                    formula_sort(target).and_then(|s| snapshot.bit_vector_width(s))
                else {
                    return Ok(None);
                };
                let Some(extra) = width.checked_sub(target_width) else {
                    return Ok(None);
                };
                let Some(value) =
                    self.project_word(snapshot, target, sort, O::ZeroExtend(extra), control)?
                else {
                    return Ok(None);
                };
                let value = if low == 0 {
                    value
                } else {
                    let amount = Self::number(snapshot, sort, Integer::from(low))?;
                    let Some(value) =
                        self.shift(snapshot, O::Shl, sort, &value, &amount, control)?
                    else {
                        return Ok(None);
                    };
                    value
                };
                Ok(Some((0, value)))
            }
            (O::ZeroExtend(_) | O::SignExtend(_), [argument]) => {
                let Some(sort) = formula_sort(argument) else {
                    return Ok(None);
                };
                let Some(width) = snapshot.bit_vector_width(sort) else {
                    return Ok(None);
                };
                Ok(self
                    .project_word(snapshot, target, sort, O::Extract(width - 1, 0), control)?
                    .map(|value| (0, value)))
            }
            (O::Concat, [_, _]) => {
                for position in 0..2 {
                    if !self.closed(&arguments[1 - position], control)? {
                        continue;
                    }
                    let Some(sort) = formula_sort(&arguments[position]) else {
                        continue;
                    };
                    let Some(width) = snapshot.bit_vector_width(sort) else {
                        continue;
                    };
                    let low = if position == 0 {
                        let Some(width) =
                            formula_sort(&arguments[1]).and_then(|s| snapshot.bit_vector_width(s))
                        else {
                            continue;
                        };
                        width
                    } else {
                        0
                    };
                    let Some(high) = low.checked_add(width).and_then(|end| end.checked_sub(1))
                    else {
                        continue;
                    };
                    if let Some(value) =
                        self.project_word(snapshot, target, sort, O::Extract(high, low), control)?
                    {
                        return Ok(Some((position, value)));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }
}
