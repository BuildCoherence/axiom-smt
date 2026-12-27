use super::*;

struct WordPaths {
    shifts: Vec<bool>,
    nodes: usize,
    signed_pair: bool,
}

enum Seed<'a> {
    SignedMaximum,
    SignedMinimum,
    Witness(usize),
    Target(&'a Formula),
}

// A named equality target can itself be the word before an identity
// shift. Try it in every data slot while zeroing the distances. This
// only proposes a tuple; the masks and all side conditions remain.
fn equality_target(body: &Formula, sort: Sort) -> Option<&Formula> {
    let body = match body {
        Formula::Ground {
            operator: Operator::Not,
            arguments,
            ..
        } => arguments.first()?,
        _ => body,
    };
    let Formula::Ground {
        operator: Operator::Equal,
        arguments,
        ..
    } = body
    else {
        return None;
    };
    arguments.iter().find(|term| {
        matches!(term, Formula::Ground {
        operator: Operator::Apply(_), arguments, sort: s
    } if arguments.is_empty() && *s == sort)
    })
}

impl Instances {
    fn word_paths(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &Formula,
        width: u32,
        binders: usize,
        control: &CheckControl,
    ) -> Result<Option<WordPaths>, Incomplete> {
        let mut shifts = Vec::new();
        reserve(&mut shifts, binders, control)?;
        shifts.resize(binders, false);
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push((body, false));
        let mut eligible = false;
        let mut signed_pair = false;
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
                            if binders == 2 && matches!(kind, O::Slt | O::Sle | O::Sgt | O::Sge) {
                                signed_pair |= matches!(
                                    arguments.as_ref(),
                                    [Formula::Bound { index: a, .. }, Formula::Bound { index: b, .. }] if a != b
                                );
                            }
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
        Ok(eligible.then_some(WordPaths {
            shifts,
            nodes,
            signed_pair,
        }))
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
            if binders.is_empty() || (binders.len() == 1 && lowering.witness_sorts().is_empty()) {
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
            let Some(WordPaths {
                shifts,
                nodes,
                signed_pair,
            }) = self.word_paths(
                snapshot,
                &lowering.atoms[target].body,
                width,
                count,
                control,
            )?
            else {
                continue;
            };
            if count == 1 && !shifts[0] {
                continue;
            }
            if !self.invertibility_charge(width, nodes, control)? {
                return Ok(());
            }
            let body = lowering.atoms[target].body.copy_with(control)?;
            let mut proposals = 0usize;
            let mut seeds = 0usize;
            let equality = equality_target(&body, sort)
                .filter(|_| count > 1 && shifts.iter().any(|&shift| shift))
                .map(Seed::Target);
            // Fix one side at a signed extremum so the other side can project its
            // comparison preimage through the masks even without a Skolem seed.
            let extremes = [Seed::SignedMaximum, Seed::SignedMinimum]
                .into_iter()
                .filter(|_| signed_pair);
            let symbols = (0..lowering.witness_sorts().len()).map(Seed::Witness);
            for origin in equality.into_iter().chain(extremes).chain(symbols) {
                if proposals >= PROPOSALS_PER_ATOM
                    || seeds >= INITIAL_TERMS_PER_SORT
                    || self.work >= EVALUATION_NODES
                {
                    break;
                }
                if matches!(origin, Seed::Witness(symbol) if lowering.witness_sorts()[symbol] != sort)
                {
                    continue;
                }
                if !self.invertibility_charge(width, count, control)? {
                    return Ok(());
                }
                let seed = match origin {
                    Seed::Target(word) => word.copy_with(control)?,
                    Seed::SignedMaximum => {
                        Self::number(snapshot, sort, (Integer::from(1) << (width - 1)) - 1)?
                    }
                    Seed::SignedMinimum => {
                        Self::number(snapshot, sort, Integer::from(1) << (width - 1))?
                    }
                    Seed::Witness(symbol) => Formula::Witness {
                        symbol: u32::try_from(symbol).map_err(|_| Incomplete::Originals)?,
                        sort,
                    },
                };
                seeds += 1;
                if count == 1 {
                    lowering.instantiate_with(
                        AtomId(target as u32),
                        &[seed],
                        lemma_budget,
                        control,
                    )?;
                    proposals += 1;
                    continue;
                }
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
                if matches!(origin, Seed::Target(_)) {
                    continue;
                }
                for correlated in [false, true] {
                    for step in 0..count {
                        // In the zero-distance pass constrain the distance before
                        // reconstructing the shifted word, in either binder order.
                        let pivot = if !correlated && count == 2 && shifts[0] && !shifts[1] {
                            1 - step
                        } else {
                            step
                        };
                        if proposals >= PROPOSALS_PER_ATOM
                            || !self.invertibility_charge(width, nodes + count, control)?
                        {
                            break;
                        }
                        // Hold the other operand at the witness distance while
                        // inverting a shift, regardless of which binder came first.
                        if correlated && count == 2 {
                            let other = 1 - pivot;
                            if shifts[count - 1 - other] {
                                tuple[other] = seed.copy_with(control)?;
                            }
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
                        } else if count == 2 && shifts[count - 1 - pivot] {
                            let bounds = self.bit_bounds(snapshot, &partial, sort, control)?;
                            if bounds.lower.is_empty() {
                                None
                            } else {
                                let mut distances = Vec::new();
                                self.retain_candidate(
                                    snapshot,
                                    tuple[pivot].copy_with(control)?,
                                    &bounds,
                                    sort,
                                    &mut distances,
                                    control,
                                )?;
                                distances.into_iter().next()
                            }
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
