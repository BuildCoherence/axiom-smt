use super::*;

impl Instances {
    fn invertibility_charge(
        &mut self,
        width: u32,
        count: usize,
        control: &CheckControl,
    ) -> Result<bool, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let charge = usize::try_from(width)
            .ok()
            .and_then(|width| width.checked_mul(count))
            .and_then(|cost| self.work.checked_add(cost));
        match charge {
            Some(work) if work <= EVALUATION_NODES => {
                self.work = work;
                Ok(true)
            }
            _ => {
                self.work = EVALUATION_NODES;
                Ok(false)
            }
        }
    }

    fn invertibility_scan(
        &mut self,
        body: &Formula,
        width: u32,
        control: &CheckControl,
    ) -> Result<Option<usize>, Incomplete> {
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push(body);
        let mut nodes = 0usize;
        while let Some(formula) = pending.pop() {
            if !self.invertibility_charge(width, 1, control)? {
                return Ok(None);
            }
            nodes += 1;
            match formula {
                Formula::Ground { arguments, .. } => {
                    reserve(&mut pending, arguments.len(), control)?;
                    pending.extend(arguments.iter());
                }
                Formula::Forall { body, .. } => {
                    reserve(&mut pending, 1, control)?;
                    pending.push(body);
                }
                _ => {}
            }
        }
        Ok(Some(nodes))
    }

    #[allow(clippy::too_many_arguments)]
    fn invertibility_tuple(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        polynomial: &Polynomial,
        pivot: usize,
        zeros: u32,
        inverse: &Integer,
        seed: u32,
        high: bool,
        control: &CheckControl,
    ) -> Result<Option<Vec<Formula>>, Incomplete> {
        let width = snapshot
            .bit_vector_width(sort)
            .ok_or(Incomplete::Originals)?;
        if !self.invertibility_charge(width, polynomial.bound.len() + 1, control)? {
            return Ok(None);
        }
        let modulus = Integer::from(1) << width;
        let mut constant = -polynomial.constant.clone();
        if seed != 0 {
            for (index, coefficient) in polynomial.bound.iter().enumerate() {
                if index != pivot {
                    constant -= coefficient;
                }
            }
        }
        let mut terms = FxHashMap::default();
        terms
            .try_reserve(polynomial.terms.len())
            .map_err(|_| memory_stop(control))?;
        for (term, coefficient) in &polynomial.terms {
            if self.invertibility_scan(term, width, control)?.is_none()
                || !self.invertibility_charge(width, 1, control)?
            {
                return Ok(None);
            }
            terms.insert(term.copy_with(control)?, -coefficient.clone());
        }
        let Some(residual) =
            self.affine_term(snapshot, sort, constant, terms, &modulus, control)?
        else {
            return Ok(None);
        };
        if self
            .invertibility_scan(&residual, width, control)?
            .is_none()
        {
            return Ok(None);
        }
        let operator = if let Some(&operator) = self.operations.get(&(O::Lshr, sort)) {
            operator
        } else {
            let operator = snapshot
                .extend_bit_vector_logical_shift_right(sort)
                .map_err(|_| Incomplete::Originals)?;
            self.operations
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            self.operations.insert((O::Lshr, sort), operator);
            operator
        };
        let amount = Self::number(snapshot, sort, Integer::from(zeros))?;
        let mut arguments = Vec::new();
        reserve(&mut arguments, 2, control)?;
        arguments.push(residual);
        arguments.push(amount);
        let mut term = Formula::Ground {
            operator,
            sort,
            arguments: arguments.into_boxed_slice(),
        };
        if inverse != &Integer::from(1) {
            if !self.invertibility_charge(width, 1, control)? {
                return Ok(None);
            }
            let quotient: Integer = Integer::from(1) << (width - zeros);
            let negative = if inverse == &Integer::from(&quotient - 1) {
                if !self.operations.contains_key(&(O::Negate, sort)) {
                    let operator = snapshot
                        .extend_bit_vector_negate(sort)
                        .map_err(|_| Incomplete::Originals)?;
                    self.operations
                        .try_reserve(1)
                        .map_err(|_| memory_stop(control))?;
                    self.operations.insert((O::Negate, sort), operator);
                }
                self.apply(O::Negate, sort, &[&term], control)?
            } else {
                None
            };
            term = if let Some(negative) = negative {
                negative
            } else {
                let factor = Self::number(snapshot, sort, inverse.clone())?;
                let Some(scaled) =
                    self.affine_apply(snapshot, O::Multiply, sort, &term, &factor, control)?
                else {
                    return Ok(None);
                };
                scaled
            };
        }
        if high {
            if !self.invertibility_charge(width, 1, control)? {
                return Ok(None);
            }
            let quotient: Integer = Integer::from(1) << (width - zeros);
            let mask = Self::number(snapshot, sort, modulus - quotient)?;
            let Some(shifted) = self.affine_apply(snapshot, O::Add, sort, &term, &mask, control)?
            else {
                return Ok(None);
            };
            term = shifted;
        }
        let mut tuple = Vec::new();
        reserve(&mut tuple, polynomial.bound.len(), control)?;
        for _ in &polynomial.bound {
            tuple.push(Self::number(snapshot, sort, Integer::from(seed))?);
        }
        let Some(position) = tuple.len().checked_sub(pivot + 1) else {
            return Ok(None);
        };
        tuple[position] = term;
        Ok(Some(tuple))
    }

    pub(in super::super::super) fn extend_invertibility(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        lemma_budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if !self.captured {
            self.capture(snapshot, lowering, control)?;
        }
        let end = lowering.atoms.len();
        while self.next_invertibility_atom < end && self.work < EVALUATION_NODES {
            let target = self.next_invertibility_atom;
            self.next_invertibility_atom += 1;
            let binders = &lowering.atoms[target].binders;
            let Some(&sort) = binders.first() else {
                continue;
            };
            let Some(width) = snapshot.bit_vector_width(sort) else {
                continue;
            };
            if binders.iter().any(|found| *found != sort) {
                continue;
            }
            let Some(nodes) =
                self.invertibility_scan(&lowering.atoms[target].body, width, control)?
            else {
                return Ok(());
            };
            let polynomials = self.affine_equalities(
                snapshot,
                &lowering.atoms[target].body,
                sort,
                binders.len(),
                control,
            )?;
            if !self.invertibility_charge(width, 1, control)? {
                return Ok(());
            }
            let modulus = Integer::from(1) << width;
            let mut proposals = 0usize;
            for polynomial in &polynomials {
                if proposals >= PROPOSALS_PER_ATOM {
                    break;
                }
                for (pivot, coefficient) in polynomial.bound.iter().enumerate() {
                    if proposals >= PROPOSALS_PER_ATOM {
                        break;
                    }
                    if !self.invertibility_charge(width, 1, control)? {
                        return Ok(());
                    }
                    let coefficient = reduced(coefficient.clone(), &modulus);
                    let Some(zeros) = coefficient.find_one(0).filter(|zeros| *zeros > 0) else {
                        continue;
                    };
                    if !self.invertibility_charge(width, 1, control)? {
                        return Ok(());
                    }
                    let quotient: Integer = Integer::from(1) << (width - zeros);
                    let Ok(inverse) = (coefficient >> zeros).invert(&quotient) else {
                        continue;
                    };
                    for seed in [0, 1] {
                        for high in [false, true] {
                            if proposals >= PROPOSALS_PER_ATOM {
                                break;
                            }
                            if !self.invertibility_charge(width, nodes, control)? {
                                return Ok(());
                            }
                            if let Some(tuple) = self.invertibility_tuple(
                                snapshot, sort, polynomial, pivot, zeros, &inverse, seed, high,
                                control,
                            )? {
                                lowering.instantiate_with(
                                    AtomId(target as u32),
                                    &tuple,
                                    lemma_budget,
                                    control,
                                )?;
                                proposals += 1;
                            }
                        }
                    }
                }
            }
        }
        self.extend_word_paths(snapshot, lowering, lemma_budget, control)
    }
}

#[path = "bit_vector_preimages.rs"]
mod preimages;

#[cfg(test)]
#[path = "bit_vector_invertibility_tests.rs"]
mod tests;
