use super::*;
use crate::engine::quantified::substitute_with;

#[path = "bit_vector_invertibility.rs"]
mod invertibility;

#[derive(Default)]
struct Polynomial {
    terms: FxHashMap<Formula, Integer>,
    bound: Vec<Integer>,
    uses_innermost: bool,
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
                result.uses_innermost |= *index == 0;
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

    // An equality below a quantifier can still determine the outer
    // variable when all the inner coefficients cancel. Use that value
    // only to instantiate the original, unmodified quantified body.
    pub(in super::super) fn nested_affine(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let start = lowering.atoms.len();
        for target in 0..start {
            let atom = &lowering.atoms[target];
            let &[sort] = atom.binders.as_ref() else {
                continue;
            };
            if snapshot.bit_vector_width(sort).is_none() || !has_nested(&atom.body) {
                continue;
            }
            if !self.captured {
                self.capture(snapshot, lowering, control)?;
            }
            let mut pending = Vec::new();
            reserve(&mut pending, 1, control)?;
            pending.push(&atom.body);
            let mut proposals = Vec::new();
            while let Some(node) = pending.pop() {
                if !self.visit(control)? || proposals.len() >= 8 {
                    break;
                }
                match node {
                    Formula::Ground { arguments, .. } => {
                        reserve(&mut pending, arguments.len(), control)?;
                        pending.extend(arguments.iter());
                    }
                    Formula::Forall { binders, body }
                        if binders.len() <= 8 && binders.iter().all(|&s| s == sort) =>
                    {
                        let n = binders.len();
                        for mut equation in
                            self.affine_equalities(snapshot, body, sort, n + 1, control)?
                        {
                            // Ignore unrelated ground-side constraints. Only
                            // follow a variable that actually cancelled out.
                            if !equation.uses_innermost
                                || equation.bound[..n].iter().any(|c| *c != 0)
                            {
                                continue;
                            }
                            equation.bound.drain(..n);
                            if let Some(tuple) = self.affine_tuple(
                                snapshot,
                                sort,
                                &equation,
                                &Polynomial::default(),
                                false,
                                control,
                            )? {
                                reserve(&mut proposals, 1, control)?;
                                proposals.push(tuple);
                                if proposals.len() == 8 {
                                    break;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            for tuple in proposals {
                lowering.instantiate_with(AtomId(target as u32), &tuple, budget, control)?;
            }
        }
        // Exposed inner atoms can occur in either polarity. Both the
        // zero instance and the fresh Skolem lemma go through admission.
        for i in start..lowering.atoms.len() {
            let atom = &lowering.atoms[i];
            if atom.binders.len() > 8 || has_nested(&atom.body) {
                continue;
            }
            let mut tuple = Vec::new();
            reserve(&mut tuple, atom.binders.len(), control)?;
            for &sort in &atom.binders {
                let value = seeds(snapshot, &[sort], false)?.remove(0);
                tuple.push(literal(snapshot, sort, &value)?);
            }
            let id = AtomId(i as u32);
            lowering.instantiate_with(id, &tuple, budget, control)?;
            lowering.skolemize_with(id, control)?;
        }
        Ok(())
    }

    // Match the witness coefficients one-to-one to the variables shared
    // by two equalities. Moving one unit to a spare variable of equal
    // weight preserves the full sum but changes the restricted one.
    pub(in super::super) fn seed_balanced(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let end = lowering.atoms.len();
        if !(2..=16).contains(&end) {
            return Ok(());
        }
        // Only a negative occurrence can supply a required witness.
        // Leave mixed-polarity sources to the ordinary model-guided pass.
        let positive = must_hold(lowering);
        for target in 0..end {
            let atom = &lowering.atoms[target];
            let n = atom.binders.len();
            if !positive[target]
                || !(2..=16).contains(&n)
                || !matches!(
                    atom.body,
                    Formula::Ground {
                        operator: Operator::Or | Operator::Implies,
                        ..
                    }
                )
            {
                continue;
            }
            let sort = atom.binders[0];
            let Some(width) = snapshot.bit_vector_width(sort) else {
                continue;
            };
            if width > 128 || atom.binders.iter().any(|&s| s != sort) {
                continue;
            }
            let templates = self.affine_equalities(snapshot, &atom.body, sort, n, control)?;
            let [a, b] = templates.as_slice() else {
                continue;
            };
            let modulus = Integer::from(1) << width;
            let common = |i: usize| a.bound[n - 1 - i] != 0 && b.bound[n - 1 - i] != 0;
            let arity = (0..n).filter(|&i| common(i)).count();
            if arity == 0 || arity == n {
                continue;
            }
            for (source, &is_positive) in positive.iter().enumerate().take(end) {
                let entry = &lowering.atoms[source];
                if is_positive
                    || entry.skolemized
                    || entry.binders.len() != arity
                    || entry.binders.iter().any(|&s| s != sort)
                {
                    continue;
                }
                let sources =
                    self.affine_equalities(snapshot, &entry.body, sort, arity, control)?;
                let [equation] = sources.as_slice() else {
                    continue;
                };
                for whole in [a, b] {
                    let weight = |i: usize| reduced(whole.bound[n - 1 - i].clone(), &modulus);
                    let Some((pivot, spare)) = (0..n)
                        .filter(|&i| common(i) && weight(i) != 0)
                        .find_map(|i| {
                            (0..n)
                                .find(|&j| !common(j) && weight(j) == weight(i))
                                .map(|j| (i, j))
                        })
                    else {
                        continue;
                    };
                    let mut slots = [None; 16];
                    for (k, c) in equation.bound.iter().rev().enumerate() {
                        let pos = reduced(c.clone(), &modulus);
                        let neg = reduced(-c.clone(), &modulus);
                        if let Some(i) = (0..n).find(|&i| {
                            common(i)
                                && slots[i].is_none()
                                && (weight(i) == pos || weight(i) == neg)
                        }) {
                            slots[i] = Some(k);
                        }
                    }
                    if slots.iter().flatten().count() != arity {
                        continue;
                    }
                    if !self.captured {
                        self.capture(snapshot, lowering, control)?;
                    }
                    if !self.operations.contains_key(&(O::Add, sort)) {
                        continue;
                    }
                    lowering.skolemize_with(AtomId(source as u32), control)?;
                    let witnesses = &lowering.sources.last().ok_or(Incomplete::Originals)?.tuple;
                    let mut tuple = Vec::new();
                    reserve(&mut tuple, n, control)?;
                    for slot in &slots[..n] {
                        tuple.push(match slot {
                            Some(k) => witnesses[*k].copy_with(control)?,
                            None => Self::number(snapshot, sort, Integer::new())?,
                        });
                    }
                    let one = Self::number(snapshot, sort, Integer::from(1))?;
                    let Some(shifted) =
                        self.affine_apply(snapshot, O::Add, sort, &tuple[pivot], &one, control)?
                    else {
                        return Ok(());
                    };
                    tuple[pivot] = shifted;
                    tuple[spare] = Self::number(snapshot, sort, modulus - 1)?;
                    lowering.instantiate_with(AtomId(target as u32), &tuple, budget, control)?;
                    return Ok(());
                }
            }
        }
        Ok(())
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
