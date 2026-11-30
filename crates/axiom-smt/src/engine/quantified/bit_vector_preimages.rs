use super::*;

impl Instances {
    fn word_shift_slots(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &Formula,
        width: u32,
        binders: usize,
        control: &CheckControl,
    ) -> Result<Option<(Vec<bool>, usize)>, Incomplete> {
        let mut shifts = Vec::new();
        reserve(&mut shifts, binders, control)?;
        shifts.resize(binders, false);
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push((body, false));
        let mut eligible = false;
        let mut nodes = 0usize;
        while let Some((formula, inside_image)) = pending.pop() {
            if !self.invertibility_charge(width, 1, control)? {
                return Ok(None);
            }
            nodes += 1;
            match formula {
                Formula::Ground {
                    operator,
                    arguments,
                    ..
                } => {
                    let mut inside_image = inside_image;
                    if let Operator::BitVector(operation) = operator {
                        if let Some(kind) = snapshot
                            .bit_vector_descriptor(*operation)
                            .and_then(|d| d.operator)
                        {
                            if matches!(
                                kind,
                                O::AndBits
                                    | O::OrBits
                                    | O::Shl
                                    | O::Lshr
                                    | O::Ashr
                                    | O::Concat
                                    | O::Extract(..)
                                    | O::ZeroExtend(_)
                                    | O::SignExtend(_)
                            ) {
                                inside_image = true;
                            }
                            if matches!(kind, O::Shl | O::Lshr | O::Ashr) {
                                if let Some(Formula::Bound { index, .. }) = arguments.get(1) {
                                    if let Some(slot) = shifts.get_mut(*index as usize) {
                                        *slot = true;
                                    }
                                }
                            }
                        }
                    }
                    reserve(&mut pending, arguments.len(), control)?;
                    pending.extend(arguments.iter().map(|argument| (argument, inside_image)));
                }
                Formula::Forall { .. } => return Ok(None),
                Formula::Bound { index, .. } if inside_image && (*index as usize) < binders => {
                    eligible = true;
                }
                _ => {}
            }
        }
        Ok(eligible.then_some((shifts, nodes)))
    }

    pub(super) fn extend_word_paths(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        lemma_budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let end = lowering.atoms.len();
        while self.next_word_atom < end && self.work < EVALUATION_NODES {
            let target = self.next_word_atom;
            self.next_word_atom += 1;
            let binders = &lowering.atoms[target].binders;
            if binders.len() < 2 {
                continue;
            }
            let sort = binders[0];
            let Some(width) = snapshot.bit_vector_width(sort) else {
                continue;
            };
            if binders.iter().any(|found| *found != sort) {
                continue;
            }
            let count = binders.len();
            let Some((shifts, nodes)) = self.word_shift_slots(
                snapshot,
                &lowering.atoms[target].body,
                width,
                count,
                control,
            )?
            else {
                continue;
            };
            if !self.invertibility_charge(width, nodes, control)? {
                return Ok(());
            }
            let body = lowering.atoms[target].body.copy_with(control)?;
            let mut proposals = 0usize;
            let mut seeds = 0usize;
            for symbol in 0..lowering.witness_sorts().len() {
                if proposals >= PROPOSALS_PER_ATOM
                    || seeds >= INITIAL_TERMS_PER_SORT
                    || self.work >= EVALUATION_NODES
                {
                    break;
                }
                if lowering.witness_sorts()[symbol] != sort {
                    continue;
                }
                seeds += 1;
                if !self.invertibility_charge(width, count, control)? {
                    return Ok(());
                }
                let seed = Formula::Witness {
                    symbol: u32::try_from(symbol).map_err(|_| Incomplete::Originals)?,
                    sort,
                };
                let mut tuple = Vec::new();
                reserve(&mut tuple, count, control)?;
                for outer in 0..count {
                    tuple.push(if shifts[count - 1 - outer] {
                        Self::number(snapshot, sort, Integer::from(0))?
                    } else {
                        seed.copy_with(control)?
                    });
                }
                if shifts.iter().any(|shift| *shift) {
                    lowering.instantiate_with(
                        AtomId(target as u32),
                        &tuple,
                        lemma_budget,
                        control,
                    )?;
                    proposals += 1;
                }
                for correlated in [false, true] {
                    for pivot in 0..count {
                        if proposals >= PROPOSALS_PER_ATOM
                            || !self.invertibility_charge(width, nodes + count, control)?
                        {
                            break;
                        }
                        let mut partial_tuple = Vec::new();
                        reserve(&mut partial_tuple, count, control)?;
                        for (position, term) in tuple.iter().enumerate() {
                            partial_tuple.push(if position == pivot {
                                Formula::Bound { index: 0, sort }
                            } else {
                                term.copy_with(control)?
                            });
                        }
                        let partial = crate::engine::quantified::substitute_with(
                            &body,
                            &partial_tuple,
                            0,
                            0,
                            control,
                        )?;
                        let candidates = self.path_candidates(
                            snapshot,
                            &partial,
                            sort,
                            (&HashMap::new(), &HashMap::new()),
                            control,
                        )?;
                        let selected = if correlated {
                            candidates
                                .first()
                                .map(|term| term.copy_with(control))
                                .transpose()?
                        } else {
                            None
                        };
                        for term in candidates {
                            if proposals >= PROPOSALS_PER_ATOM
                                || !self.invertibility_charge(width, nodes + count, control)?
                            {
                                break;
                            }
                            tuple[pivot] = term;
                            lowering.instantiate_with(
                                AtomId(target as u32),
                                &tuple,
                                lemma_budget,
                                control,
                            )?;
                            proposals += 1;
                        }
                        tuple[pivot] = if let Some(selected) = selected {
                            selected
                        } else if shifts[count - 1 - pivot] {
                            Self::number(snapshot, sort, Integer::from(0))?
                        } else {
                            seed.copy_with(control)?
                        };
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "bit_vector_preimages_tests.rs"]
mod tests;
