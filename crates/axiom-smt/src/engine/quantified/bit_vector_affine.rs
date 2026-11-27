use super::*;
use crate::engine::quantified::substitute_with;

#[path = "bit_vector_invertibility.rs"]
mod invertibility;

#[derive(Default)]
struct Polynomial {
    terms: FxHashMap<Formula, Integer>,
    bound: Vec<Integer>,
    constant: Integer,
}

fn reduced(mut value: Integer, modulus: &Integer) -> Integer {
    value %= modulus;
    if value < 0 {
        value += modulus;
    }
    value
}

impl Instances {
    #[allow(clippy::too_many_arguments)]
    fn collect_affine(
        &mut self,
        snapshot: &QuerySnapshot,
        formula: &Formula,
        sort: Sort,
        factor: Integer,
        result: &mut Polynomial,
        control: &CheckControl,
        depth: usize,
    ) -> Result<bool, Incomplete> {
        if depth > MAX_DEPTH || !self.visit(control)? {
            return Ok(false);
        }
        match formula {
            Formula::Bound { index, sort: found } if *found == sort => {
                let Some(coefficient) = result.bound.get_mut(*index as usize) else {
                    return Ok(false);
                };
                *coefficient += factor;
                return Ok(true);
            }
            Formula::Ground {
                operator,
                sort: found,
                arguments,
            } if *found == sort => {
                if let Some(Value::Word(word)) = closed_value(
                    snapshot,
                    formula,
                    &HashMap::new(),
                    &HashMap::new(),
                    control,
                    0,
                ) {
                    result.constant += factor * integer(&word);
                    return Ok(true);
                }
                let kind = match operator {
                    Operator::BitVector(operation) => snapshot
                        .bit_vector_descriptor(*operation)
                        .and_then(|descriptor| descriptor.operator),
                    _ => None,
                };
                match (kind, arguments.as_ref()) {
                    (Some(O::Add), arguments) if arguments.len() > 2 => {
                        for argument in arguments {
                            if !self.collect_affine(
                                snapshot,
                                argument,
                                sort,
                                factor.clone(),
                                result,
                                control,
                                depth + 1,
                            )? {
                                return Ok(false);
                            }
                        }
                        return Ok(true);
                    }
                    (Some(O::Add), [left, right]) => {
                        return Ok(self.collect_affine(
                            snapshot,
                            left,
                            sort,
                            factor.clone(),
                            result,
                            control,
                            depth + 1,
                        )? && self.collect_affine(
                            snapshot,
                            right,
                            sort,
                            factor,
                            result,
                            control,
                            depth + 1,
                        )?);
                    }
                    (Some(O::Subtract), [left, right]) => {
                        return Ok(self.collect_affine(
                            snapshot,
                            left,
                            sort,
                            factor.clone(),
                            result,
                            control,
                            depth + 1,
                        )? && self.collect_affine(
                            snapshot,
                            right,
                            sort,
                            -factor,
                            result,
                            control,
                            depth + 1,
                        )?);
                    }
                    (Some(O::Negate), [argument]) => {
                        return self.collect_affine(
                            snapshot,
                            argument,
                            sort,
                            -factor,
                            result,
                            control,
                            depth + 1,
                        );
                    }
                    (Some(O::Multiply), [left, right]) => {
                        for (coefficient, expression) in [(left, right), (right, left)] {
                            if let Some(Value::Word(word)) = closed_value(
                                snapshot,
                                coefficient,
                                &HashMap::new(),
                                &HashMap::new(),
                                control,
                                0,
                            ) {
                                return self.collect_affine(
                                    snapshot,
                                    expression,
                                    sort,
                                    factor * integer(&word),
                                    result,
                                    control,
                                    depth + 1,
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            Formula::Witness { sort: found, .. } if *found == sort => {}
            _ => return Ok(false),
        }
        if !self.closed(formula, control)? {
            return Ok(false);
        }
        result
            .terms
            .try_reserve(1)
            .map_err(|_| memory_stop(control))?;
        *result.terms.entry(formula.copy_with(control)?).or_default() += factor;
        Ok(true)
    }

    fn affine_equalities(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &Formula,
        sort: Sort,
        binders: usize,
        control: &CheckControl,
    ) -> Result<Vec<Polynomial>, Incomplete> {
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push(body);
        let mut result = Vec::new();
        while let Some(formula) = pending.pop() {
            if !self.visit(control)? {
                break;
            }
            let Formula::Ground {
                operator,
                arguments,
                ..
            } = formula
            else {
                continue;
            };
            reserve(&mut pending, arguments.len(), control)?;
            pending.extend(arguments.iter());
            if !matches!(operator, Operator::Equal | Operator::Distinct) || arguments.len() != 2 {
                continue;
            }
            let mut polynomial = Polynomial::default();
            reserve(&mut polynomial.bound, binders, control)?;
            polynomial.bound.resize_with(binders, Integer::new);
            if self.collect_affine(
                snapshot,
                &arguments[0],
                sort,
                Integer::from(1),
                &mut polynomial,
                control,
                0,
            )? && self.collect_affine(
                snapshot,
                &arguments[1],
                sort,
                Integer::from(-1),
                &mut polynomial,
                control,
                0,
            )? {
                reserve(&mut result, 1, control)?;
                result.push(polynomial);
            }
        }
        Ok(result)
    }

    fn affine_apply(
        &mut self,
        snapshot: &mut QuerySnapshot,
        kind: O,
        sort: Sort,
        left: &Formula,
        right: &Formula,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        let Some(&operator) = self.operations.get(&(kind, sort)) else {
            return Ok(None);
        };
        let Operator::BitVector(operation) = operator else {
            return Ok(None);
        };
        let Some(descriptor) = snapshot.bit_vector_descriptor(operation) else {
            return Ok(None);
        };
        let arity = descriptor.arguments.len();
        if arity < 2 || !self.visit(control)? {
            return Ok(None);
        }
        let mut arguments = Vec::new();
        reserve(&mut arguments, arity, control)?;
        arguments.push(left.copy_with(control)?);
        arguments.push(right.copy_with(control)?);
        for _ in 2..arity {
            arguments.push(Self::number(
                snapshot,
                sort,
                Integer::from(u32::from(kind == O::Multiply)),
            )?);
        }
        Ok(Some(Formula::Ground {
            operator,
            sort,
            arguments: arguments.into_boxed_slice(),
        }))
    }

    fn affine_term(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        constant: Integer,
        terms: FxHashMap<Formula, Integer>,
        modulus: &Integer,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        let mut sum = None;
        let constant = reduced(constant, modulus);
        if constant != 0 {
            sum = Some(Self::number(snapshot, sort, constant)?);
        }
        for (term, coefficient) in terms {
            let coefficient = reduced(coefficient, modulus);
            if coefficient == 0 {
                continue;
            }
            let scaled = if coefficient == 1 {
                Some(term)
            } else if coefficient == Integer::from(modulus - 1)
                && !self.operations.contains_key(&(O::Multiply, sort))
            {
                self.negate(snapshot, sort, &term, control)?
            } else {
                let coefficient = Self::number(snapshot, sort, coefficient)?;
                self.affine_apply(snapshot, O::Multiply, sort, &coefficient, &term, control)?
            };
            let Some(scaled) = scaled else {
                return Ok(None);
            };
            sum = match sum {
                None => Some(scaled),
                Some(previous) => {
                    self.affine_apply(snapshot, O::Add, sort, &previous, &scaled, control)?
                }
            };
            if sum.is_none() {
                return Ok(None);
            }
        }
        match sum {
            Some(sum) => Ok(Some(sum)),
            None => Self::number(snapshot, sort, Integer::new()).map(Some),
        }
    }

    fn affine_tuple(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        template: &Polynomial,
        source: &Polynomial,
        reverse: bool,
        control: &CheckControl,
    ) -> Result<Option<Vec<Formula>>, Incomplete> {
        let width = snapshot
            .bit_vector_width(sort)
            .ok_or(Incomplete::Originals)?;
        let modulus = Integer::from(1) << width;
        let pivot = template
            .bound
            .iter()
            .enumerate()
            .filter_map(|(index, coefficient)| {
                let coefficient = reduced(coefficient.clone(), &modulus);
                coefficient
                    .find_one(0)
                    .map(|zeros| (index, zeros, coefficient))
            })
            .min_by_key(|(_, zeros, _)| *zeros);
        let Some((index, zeros, coefficient)) = pivot else {
            return Ok(None);
        };
        let divisor = Integer::from(1) << zeros;
        let quotient_modulus = Integer::from(&modulus / &divisor);
        let Ok(inverse) = (coefficient / &divisor).invert(&quotient_modulus) else {
            return Ok(None);
        };
        let mut terms = FxHashMap::default();
        for (term, factor) in &source.terms {
            if !self.visit(control)? {
                return Ok(None);
            }
            terms.try_reserve(1).map_err(|_| memory_stop(control))?;
            terms.insert(
                term.copy_with(control)?,
                if reverse {
                    -factor.clone()
                } else {
                    factor.clone()
                },
            );
        }
        for (term, factor) in &template.terms {
            if !self.visit(control)? {
                return Ok(None);
            }
            terms.try_reserve(1).map_err(|_| memory_stop(control))?;
            *terms.entry(term.copy_with(control)?).or_default() -= factor;
        }
        let mut constant = if reverse {
            -source.constant.clone()
        } else {
            source.constant.clone()
        };
        constant -= &template.constant;
        let mut divide = |coefficient: &mut Integer| {
            *coefficient = reduced(coefficient.clone(), &modulus);
            if Integer::from(&*coefficient % &divisor) != 0 {
                return false;
            }
            *coefficient /= &divisor;
            *coefficient *= &inverse;
            *coefficient = reduced(coefficient.clone(), &quotient_modulus);
            true
        };
        if !divide(&mut constant) || !terms.values_mut().all(&mut divide) {
            return Ok(None);
        }
        let Some(term) = self.affine_term(snapshot, sort, constant, terms, &modulus, control)?
        else {
            return Ok(None);
        };
        let mut tuple = Vec::new();
        reserve(&mut tuple, template.bound.len(), control)?;
        for _ in &template.bound {
            tuple.push(Self::number(snapshot, sort, Integer::new())?);
        }
        let position = tuple.len() - 1 - index;
        tuple[position] = term;
        Ok(Some(tuple))
    }

    pub(in super::super) fn extend_affine(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        lemma_budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let seen = (lowering.atoms.len(), lowering.witnesses.len());
        if self.affine_seen == seen {
            return Ok(());
        }
        self.affine_seen = seen;
        if !self.captured {
            self.capture(snapshot, lowering, control)?;
        }
        let end = lowering.atoms.len();
        if self.affine_counts.len() < end {
            let additional = end - self.affine_counts.len();
            reserve(&mut self.affine_counts, additional, control)?;
            self.affine_counts.resize(end, 0);
        }
        for target in 0..end {
            if self.affine_counts[target] >= PROPOSALS_PER_ATOM || self.work >= EVALUATION_NODES {
                continue;
            }
            let binders = &lowering.atoms[target].binders;
            let Some(&sort) = binders.first() else {
                continue;
            };
            if binders.len() < 2
                || binders.iter().any(|found| *found != sort)
                || snapshot.bit_vector_width(sort).is_none()
            {
                continue;
            }
            let templates = self.affine_equalities(
                snapshot,
                &lowering.atoms[target].body,
                sort,
                binders.len(),
                control,
            )?;
            if templates.is_empty() {
                continue;
            }
            for source in 0..end {
                if self.affine_counts[target] >= PROPOSALS_PER_ATOM || self.work >= EVALUATION_NODES
                {
                    break;
                }
                if target == source {
                    continue;
                }
                if self.affine_pairs.contains(&(target, source)) {
                    continue;
                }
                let Some(witnesses) = lowering
                    .sources
                    .iter()
                    .find(|entry| entry.skolem && entry.atom == AtomId(source as u32))
                else {
                    continue;
                };
                self.affine_pairs
                    .try_reserve(1)
                    .map_err(|_| memory_stop(control))?;
                self.affine_pairs.insert((target, source));
                let body = substitute_with(
                    &lowering.atoms[source].body,
                    &witnesses.tuple,
                    0,
                    0,
                    control,
                )?;
                let sources = self.affine_equalities(snapshot, &body, sort, 0, control)?;
                for template in &templates {
                    for polynomial in &sources {
                        for reverse in [false, true] {
                            if self.affine_counts[target] >= PROPOSALS_PER_ATOM {
                                break;
                            }
                            if let Some(tuple) = self.affine_tuple(
                                snapshot, sort, template, polynomial, reverse, control,
                            )? {
                                lowering.instantiate_with(
                                    AtomId(target as u32),
                                    &tuple,
                                    lemma_budget,
                                    control,
                                )?;
                                self.affine_counts[target] += 1;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
