use super::*;
use crate::engine::quantified::{memory_stop, reserve};
use crate::term::BitVectorOperator as O;

const PROPOSALS_PER_ATOM: usize = 32;

#[derive(Default)]
struct BitBounds<'a> {
    lower: Vec<&'a Formula>,
    upper: Vec<&'a Formula>,
}

#[derive(Default)]
pub(super) struct Instances {
    operations: FxHashMap<(O, Sort), Operator>,
    captured: bool,
    next_atom: usize,
    next_invertibility_atom: usize,
    next_word_atom: usize,
    work: usize,
    affine_pairs: crate::engine::hash::FxHashSet<(usize, usize)>,
    affine_counts: Vec<usize>,
    affine_seen: (usize, usize),
    /// The atoms [`Self::extend_holding`] has visited.
    held: crate::engine::hash::FxHashSet<usize>,
}

#[path = "bit_vector_affine.rs"]
mod affine;

#[path = "bit_vector_endpoints.rs"]
mod endpoints;

#[path = "bit_vector_projections.rs"]
mod projections;

impl Instances {
    fn visit(&mut self, control: &CheckControl) -> Result<bool, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if self.work >= EVALUATION_NODES {
            return Ok(false);
        }
        self.work += 1;
        Ok(true)
    }

    fn capture(
        &mut self,
        snapshot: &QuerySnapshot,
        lowering: &Lowering,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        let mut pending = Vec::new();
        for formula in lowering
            .roots
            .iter()
            .chain(lowering.atoms.iter().map(|a| &a.body))
        {
            reserve(&mut pending, 1, control)?;
            pending.push(formula);
        }
        while let Some(formula) = pending.pop() {
            if !self.visit(control)? {
                break;
            }
            match formula {
                Formula::Ground {
                    operator,
                    sort,
                    arguments,
                } => {
                    if let Operator::BitVector(operation) = operator {
                        if let Some(descriptor) = snapshot.bit_vector_descriptor(*operation) {
                            if let Some(kind) = descriptor.operator.filter(|kind| {
                                matches!(
                                    kind,
                                    O::Add
                                        | O::Subtract
                                        | O::Negate
                                        | O::NotBits
                                        | O::XorBits
                                        | O::Multiply
                                        | O::AndBits
                                        | O::OrBits
                                        | O::Shl
                                        | O::Lshr
                                        | O::Ashr
                                )
                            }) {
                                if descriptor.result == *sort
                                    && descriptor.arguments.iter().all(|argument| argument == sort)
                                {
                                    self.operations
                                        .try_reserve(1)
                                        .map_err(|_| memory_stop(control))?;
                                    self.operations.entry((kind, *sort)).or_insert(*operator);
                                }
                            }
                        }
                    }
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
        self.captured = true;
        Ok(())
    }

    fn closed(&mut self, formula: &Formula, control: &CheckControl) -> Result<bool, Incomplete> {
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push(formula);
        while let Some(formula) = pending.pop() {
            if !self.visit(control)? {
                return Ok(false);
            }
            match formula {
                Formula::Ground { arguments, .. } => {
                    reserve(&mut pending, arguments.len(), control)?;
                    pending.extend(arguments.iter());
                }
                Formula::Witness { .. } => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn apply(
        &mut self,
        kind: O,
        sort: Sort,
        arguments: &[&Formula],
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        if !self.visit(control)? {
            return Ok(None);
        }
        let Some(&operator) = self.operations.get(&(kind, sort)) else {
            return Ok(None);
        };
        self.apply_operator(operator, sort, arguments, control)
            .map(Some)
    }

    fn apply_operator(
        &self,
        operator: Operator,
        sort: Sort,
        arguments: &[&Formula],
        control: &CheckControl,
    ) -> Result<Formula, Incomplete> {
        let mut copied = Vec::new();
        reserve(&mut copied, arguments.len(), control)?;
        for argument in arguments {
            copied.push(argument.copy_with(control)?);
        }
        Ok(Formula::Ground {
            operator,
            sort,
            arguments: copied.into_boxed_slice(),
        })
    }

    fn number(
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        value: Integer,
    ) -> Result<Formula, Incomplete> {
        let width = snapshot
            .bit_vector_width(sort)
            .ok_or(Incomplete::Originals)?;
        let word = Word::try_from_int(width, value).map_err(|_| Incomplete::Originals)?;
        literal(snapshot, sort, &Value::Word(word))
    }

    fn negate(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        value: &Formula,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        if self.operations.contains_key(&(O::Negate, sort)) {
            return self.apply(O::Negate, sort, &[value], control);
        }
        let Some(inverted) = self.apply(O::NotBits, sort, &[value], control)? else {
            return Ok(None);
        };
        let one = Self::number(snapshot, sort, Integer::from(1))?;
        self.apply(O::Add, sort, &[&inverted, &one], control)
    }

    fn inverse_negate(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        value: &Formula,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        if let Some(negative) = self.negate(snapshot, sort, value, control)? {
            return Ok(Some(negative));
        }
        if !self.visit(control)? {
            return Ok(None);
        }
        let operator = snapshot
            .extend_bit_vector_negate(sort)
            .map_err(|_| Incomplete::Originals)?;
        self.apply_operator(operator, sort, &[value], control)
            .map(Some)
    }

    fn subtract(
        &mut self,
        snapshot: &mut QuerySnapshot,
        sort: Sort,
        left: &Formula,
        right: &Formula,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        if self.operations.contains_key(&(O::Subtract, sort)) {
            return self.apply(O::Subtract, sort, &[left, right], control);
        }
        let Some(negative) = self.inverse_negate(snapshot, sort, right, control)? else {
            return Ok(None);
        };
        self.apply(O::Add, sort, &[left, &negative], control)
    }

    fn word_visit(
        &mut self,
        snapshot: &QuerySnapshot,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<bool, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let Some(width) = snapshot
            .bit_vector_width(sort)
            .and_then(|w| usize::try_from(w).ok())
        else {
            return Ok(false);
        };
        if width > EVALUATION_NODES.saturating_sub(self.work) {
            self.work = EVALUATION_NODES;
            return Ok(false);
        }
        self.work += width;
        Ok(true)
    }

    fn shift(
        &mut self,
        snapshot: &mut QuerySnapshot,
        kind: O,
        sort: Sort,
        value: &Formula,
        amount: &Formula,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        if !self.word_visit(snapshot, sort, control)? {
            return Ok(None);
        }
        if !self.operations.contains_key(&(kind, sort)) {
            let operator = match kind {
                O::Shl => snapshot.extend_bit_vector_shift_left(sort),
                O::Lshr => snapshot.extend_bit_vector_logical_shift_right(sort),
                _ => return Ok(None),
            }
            .map_err(|_| Incomplete::Originals)?;
            self.operations
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            self.operations.insert((kind, sort), operator);
        }
        self.apply(kind, sort, &[value, amount], control)
    }

    fn bit_apply(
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
        if arity < 2
            || !matches!(kind, O::AndBits | O::OrBits)
            || descriptor.result != sort
            || descriptor.arguments.iter().any(|found| *found != sort)
            || !self.word_visit(snapshot, sort, control)?
        {
            return Ok(None);
        }
        let mut arguments = Vec::new();
        reserve(&mut arguments, arity, control)?;
        arguments.push(left.copy_with(control)?);
        arguments.push(right.copy_with(control)?);
        for _ in 2..arity {
            if !self.word_visit(snapshot, sort, control)? {
                return Ok(None);
            }
            let neutral = if kind == O::AndBits {
                (Integer::from(1)
                    << snapshot
                        .bit_vector_width(sort)
                        .ok_or(Incomplete::Originals)?)
                    - 1
            } else {
                Integer::new()
            };
            arguments.push(Self::number(snapshot, sort, neutral)?);
        }
        Ok(Some(Formula::Ground {
            operator,
            sort,
            arguments: arguments.into_boxed_slice(),
        }))
    }

    fn bit_bounds<'a>(
        &mut self,
        snapshot: &QuerySnapshot,
        body: &'a Formula,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<BitBounds<'a>, Incomplete> {
        let mut result = BitBounds::default();
        if !self.operations.contains_key(&(O::AndBits, sort))
            && !self.operations.contains_key(&(O::OrBits, sort))
        {
            return Ok(result);
        }
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push(body);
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
            pending.extend(arguments.iter().rev());
            if *operator != Operator::Equal || arguments.len() != 2 {
                continue;
            }
            for (expression, variable) in [
                (&arguments[0], &arguments[1]),
                (&arguments[1], &arguments[0]),
            ] {
                if !matches!(variable, Formula::Bound { index: 0, sort: found } if *found == sort) {
                    continue;
                }
                let Formula::Ground {
                    operator: Operator::BitVector(operation),
                    sort: found,
                    arguments,
                } = expression
                else {
                    continue;
                };
                let Some(descriptor) = snapshot.bit_vector_descriptor(*operation) else {
                    continue;
                };
                let Some(kind @ (O::AndBits | O::OrBits)) = descriptor.operator else {
                    continue;
                };
                if *found != sort
                    || arguments.len() < 2
                    || descriptor.arguments.len() != arguments.len()
                    || descriptor.result != sort
                    || descriptor.arguments.iter().any(|found| *found != sort)
                {
                    continue;
                }
                let mut masks = Vec::new();
                let mut operands = Vec::new();
                reserve(&mut operands, arguments.len(), control)?;
                operands.extend(arguments.iter().rev());
                let mut occurrences = 0;
                let mut valid = true;
                while let Some(argument) = operands.pop() {
                    if !self.visit(control)? || formula_sort(argument) != Some(sort) {
                        valid = false;
                        break;
                    }
                    if argument == variable {
                        occurrences += 1;
                        if occurrences > 1 {
                            valid = false;
                            break;
                        }
                        continue;
                    }
                    if let Formula::Ground {
                        operator: Operator::BitVector(operation),
                        arguments,
                        ..
                    } = argument
                    {
                        if let Some(descriptor) = snapshot.bit_vector_descriptor(*operation) {
                            if descriptor.operator == Some(kind) {
                                if arguments.len() < 2
                                    || descriptor.arguments.len() != arguments.len()
                                    || descriptor.result != sort
                                    || descriptor.arguments.iter().any(|found| *found != sort)
                                {
                                    valid = false;
                                    break;
                                }
                                reserve(&mut operands, arguments.len(), control)?;
                                operands.extend(arguments.iter().rev());
                                continue;
                            }
                        }
                    }
                    if !self.closed(argument, control)? {
                        valid = false;
                        break;
                    }
                    reserve(&mut masks, 1, control)?;
                    masks.push(argument);
                }
                if valid && occurrences == 1 {
                    let destination = if kind == O::OrBits {
                        &mut result.lower
                    } else {
                        &mut result.upper
                    };
                    reserve(destination, masks.len(), control)?;
                    destination.extend(masks);
                }
            }
        }
        Ok(result)
    }

    fn retain_candidate(
        &mut self,
        snapshot: &mut QuerySnapshot,
        term: Formula,
        bounds: &BitBounds<'_>,
        sort: Sort,
        proposed: &mut Vec<Formula>,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        if proposed.len() >= PROPOSALS_PER_ATOM || proposed.contains(&term) {
            return Ok(());
        }
        let mut projected = None;
        let mut complete = true;
        'projection: for (kind, masks) in [(O::OrBits, &bounds.lower), (O::AndBits, &bounds.upper)]
        {
            for mask in masks {
                let value = projected.as_ref().unwrap_or(&term);
                let Some(next) = self.bit_apply(snapshot, kind, sort, value, mask, control)? else {
                    complete = false;
                    break 'projection;
                };
                projected = Some(next);
            }
        }
        if complete {
            if let Some(projected) = projected.filter(|candidate| !proposed.contains(candidate)) {
                reserve(proposed, 1, control)?;
                proposed.push(projected);
            }
        }
        if proposed.len() < PROPOSALS_PER_ATOM && !proposed.contains(&term) {
            reserve(proposed, 1, control)?;
            proposed.push(term);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn path(
        &mut self,
        snapshot: &mut QuerySnapshot,
        expression: &Formula,
        target: &Formula,
        model: (&HashMap<Declaration, Value>, &HashMap<u32, Value>),
        equality: bool,
        control: &CheckControl,
        depth: usize,
    ) -> Result<Option<Formula>, Incomplete> {
        let mut expression = expression;
        let mut current_target = None;
        let mut depth = depth;
        // A path has one open child because every sibling must be closed.
        'descent: loop {
            let target = current_target.as_ref().unwrap_or(target);
            if depth > MAX_DEPTH || !self.visit(control)? {
                return Ok(None);
            }
            if formula_sort(expression) != formula_sort(target) {
                return Ok(None);
            }
            match expression {
                Formula::Bound { index: 0, .. } => return target.copy_with(control).map(Some),
                Formula::Ground {
                    operator: Operator::Ite,
                    arguments,
                    ..
                } if arguments.len() == 3 && self.closed(&arguments[0], control)? => {
                    for branch in &arguments[1..] {
                        if let Some(term) = self.path(
                            snapshot,
                            branch,
                            target,
                            model,
                            equality,
                            control,
                            depth + 1,
                        )? {
                            return Ok(Some(term));
                        }
                    }
                }
                Formula::Ground {
                    operator: Operator::BitVector(operation),
                    sort,
                    arguments,
                } => {
                    let Some(kind) = snapshot
                        .bit_vector_descriptor(*operation)
                        .and_then(|d| d.operator)
                    else {
                        return Ok(None);
                    };
                    if let Some((position, next)) =
                        self.projection_path(snapshot, kind, arguments, target, control)?
                    {
                        expression = &arguments[position];
                        current_target = Some(next);
                        depth += 1;
                        continue 'descent;
                    }
                    if equality && matches!(kind, O::AndBits | O::OrBits) && arguments.len() >= 2 {
                        for (position, argument) in arguments.iter().enumerate() {
                            let mut closed = true;
                            for (other, sibling) in arguments.iter().enumerate() {
                                if position != other
                                    && (formula_sort(sibling) != Some(*sort)
                                        || !self.closed(sibling, control)?)
                                {
                                    closed = false;
                                    break;
                                }
                            }
                            if closed {
                                expression = argument;
                                depth += 1;
                                continue 'descent;
                            }
                        }
                        return Ok(None);
                    }
                    if arguments.len() == 1 {
                        let next = match kind {
                            O::Negate => self.inverse_negate(snapshot, *sort, target, control)?,
                            O::NotBits => self.apply(O::NotBits, *sort, &[target], control)?,
                            _ => None,
                        };
                        if let Some(next) = next {
                            expression = &arguments[0];
                            current_target = Some(next);
                            depth += 1;
                            continue 'descent;
                        }
                    } else if arguments.len() == 2 {
                        for position in 0..2 {
                            let other = &arguments[1 - position];
                            if !self.closed(other, control)? {
                                continue;
                            }
                            let next = match kind {
                                O::Add => self.subtract(snapshot, *sort, target, other, control)?,
                                O::Subtract if position == 0 => {
                                    self.apply(O::Add, *sort, &[target, other], control)?
                                }
                                O::Subtract => {
                                    self.subtract(snapshot, *sort, other, target, control)?
                                }
                                O::XorBits => {
                                    self.apply(O::XorBits, *sort, &[target, other], control)?
                                }
                                // Under a comparison the target is the other side, an extreme of the
                                // order or a neighbour, and a preimage only proposes an instance; for
                                // one, x << s reaches the largest signed value at x = max >> s.
                                O::Urem if position == 0 => Some(target.copy_with(control)?),
                                O::Multiply => {
                                    let value = closed_value(
                                        snapshot,
                                        other,
                                        &HashMap::new(),
                                        &HashMap::new(),
                                        control,
                                        0,
                                    );
                                    if let Some(Value::Word(word)) = value.filter(|value| matches!(value, Value::Word(word) if integer(word).get_bit(0))) {
                                        let modulus: Integer = Integer::from(1) << word.width();
                                        if integer(&word) == 1 {
                                            Some(target.copy_with(control)?)
                                        } else if let (Ok(inverse), Some(Value::Word(value))) = (
                                            integer(&word).invert(&modulus),
                                            closed_value(snapshot, target, model.0, model.1, control, 0),
                                        ) {
                                            Some(Self::number(snapshot, *sort, (integer(&value) * inverse) % modulus)?)
                                        } else { None }
                                    } else { None }
                                }
                                O::Shl if position == 0 => {
                                    self.shift(snapshot, O::Lshr, *sort, target, other, control)?
                                }
                                O::Lshr | O::Ashr if position == 0 => {
                                    self.shift(snapshot, O::Shl, *sort, target, other, control)?
                                }
                                O::Udiv | O::Sdiv if equality && position == 0 => {
                                    if !self.word_visit(snapshot, *sort, control)? {
                                        return Ok(None);
                                    }
                                    let Some(Value::Word(word)) = closed_value(
                                        snapshot,
                                        other,
                                        &HashMap::new(),
                                        &HashMap::new(),
                                        control,
                                        0,
                                    ) else {
                                        continue;
                                    };
                                    let divisor = integer(&word);
                                    let Some(shift) = divisor.find_one(0) else {
                                        continue;
                                    };
                                    if divisor.find_one(shift + 1).is_some()
                                        || (kind == O::Sdiv && shift >= word.width() - 1)
                                    {
                                        continue;
                                    }
                                    let amount =
                                        Self::number(snapshot, *sort, Integer::from(shift))?;
                                    self.shift(snapshot, O::Shl, *sort, target, &amount, control)?
                                }
                                _ => None,
                            };
                            if let Some(next) = next {
                                expression = &arguments[position];
                                current_target = Some(next);
                                depth += 1;
                                continue 'descent;
                            }
                        }
                    }
                }
                _ => {}
            }
            return Ok(None);
        }
    }

    // For a nonzero dividend s, every proper remainder r satisfies
    // s >= divisor + r > 2*r. The divisor s - floor((s-1)/2) attains
    // that upper bound. Zero and guarded divisors still use ordinary
    // checked instances, so no feasibility assumption enters the proof.
    fn remainder_divisor(
        &mut self,
        snapshot: &mut QuerySnapshot,
        expression: &Formula,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<Option<Formula>, Incomplete> {
        let Formula::Ground {
            operator: Operator::BitVector(op),
            arguments,
            ..
        } = expression
        else {
            return Ok(None);
        };
        let [s, Formula::Bound { index: 0, .. }] = arguments.as_ref() else {
            return Ok(None);
        };
        if snapshot.bit_vector_descriptor(*op).and_then(|d| d.operator) != Some(O::Urem)
            || formula_sort(s) != Some(sort)
            || !self.closed(s, control)?
        {
            return Ok(None);
        }
        let one = Self::number(snapshot, sort, Integer::from(1))?;
        let Some(previous) = self.subtract(snapshot, sort, s, &one, control)? else {
            return Ok(None);
        };
        let Some(half) = self.apply(O::Lshr, sort, &[&previous, &one], control)? else {
            return Ok(None);
        };
        self.subtract(snapshot, sort, s, &half, control)
    }

    fn path_candidates(
        &mut self,
        snapshot: &mut QuerySnapshot,
        body: &Formula,
        sort: Sort,
        model: (&HashMap<Declaration, Value>, &HashMap<u32, Value>),
        control: &CheckControl,
    ) -> Result<Vec<Formula>, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if snapshot.bit_vector_width(sort).is_none() {
            return Ok(Vec::new());
        }
        let bounds = self.bit_bounds(snapshot, body, sort, control)?;
        let mut pending = Vec::new();
        reserve(&mut pending, 1, control)?;
        pending.push(body);
        let mut proposed = Vec::new();
        while let Some(formula) = pending.pop() {
            if !self.visit(control)? || proposed.len() >= PROPOSALS_PER_ATOM {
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
            // For a guarded remainder, visit the value before the zero
            // test can consume the last instance with a trivial divisor.
            if let (Operator::Ite, [guard, left, right]) = (operator, arguments.as_ref()) {
                let remainder = |term: &Formula| {
                    matches!(term,
                    Formula::Ground { operator: Operator::BitVector(op), .. }
                    if snapshot.bit_vector_descriptor(*op).and_then(|d| d.operator) == Some(O::Urem))
                };
                if remainder(left) || remainder(right) {
                    pending.extend([guard, right, left]);
                } else {
                    pending.extend([right, left, guard]);
                }
            } else {
                pending.extend(arguments.iter().rev());
            }
            if let Some(divisor) = self.remainder_divisor(snapshot, formula, sort, control)? {
                self.retain_candidate(snapshot, divisor, &bounds, sort, &mut proposed, control)?;
            }
            let relation = if *operator == Operator::Equal {
                None
            } else if let Operator::BitVector(operation) = operator {
                match snapshot
                    .bit_vector_descriptor(*operation)
                    .and_then(|d| d.operator)
                {
                    Some(
                        kind @ (O::Ult
                        | O::Ule
                        | O::Ugt
                        | O::Uge
                        | O::Slt
                        | O::Sle
                        | O::Sgt
                        | O::Sge),
                    ) => Some(kind),
                    _ => continue,
                }
            } else {
                continue;
            };
            if arguments.len() != 2 {
                continue;
            }
            for (expression, target) in [
                (&arguments[0], &arguments[1]),
                (&arguments[1], &arguments[0]),
            ] {
                let expression_sort = match expression {
                    Formula::Ground { sort, .. } | Formula::Bound { sort, .. } => *sort,
                    _ => continue,
                };
                let Some(width) = snapshot.bit_vector_width(expression_sort) else {
                    continue;
                };
                if formula_sort(target) != Some(expression_sort)
                    || self.closed(expression, control)?
                    || !self.closed(target, control)?
                {
                    continue;
                }
                let mut targets = Vec::new();
                reserve(&mut targets, 5, control)?;
                targets.push(target.copy_with(control)?);
                if let Some(relation) = relation {
                    let signed = matches!(relation, O::Slt | O::Sle | O::Sgt | O::Sge);
                    let lower = if signed {
                        Integer::from(1) << (width - 1)
                    } else {
                        Integer::new()
                    };
                    let upper = if signed {
                        (Integer::from(1) << (width - 1)) - 1
                    } else {
                        (Integer::from(1) << width) - 1
                    };
                    targets.push(Self::number(snapshot, expression_sort, lower)?);
                    targets.push(Self::number(snapshot, expression_sort, upper)?);
                    let one = Self::number(snapshot, expression_sort, Integer::from(1))?;
                    if let Some(previous) =
                        self.subtract(snapshot, expression_sort, target, &one, control)?
                    {
                        targets.push(previous);
                    }
                    if let Some(next) =
                        self.apply(O::Add, expression_sort, &[target, &one], control)?
                    {
                        targets.push(next);
                    }
                }
                for target in targets {
                    if proposed.len() >= PROPOSALS_PER_ATOM {
                        break;
                    }
                    if let Some(term) = self.path(
                        snapshot,
                        expression,
                        &target,
                        model,
                        relation.is_none(),
                        control,
                        0,
                    )? {
                        self.retain_candidate(
                            snapshot,
                            term,
                            &bounds,
                            sort,
                            &mut proposed,
                            control,
                        )?;
                    }
                    if relation.is_none() {
                        if let Formula::Ground {
                            operator: Operator::BitVector(operation),
                            arguments,
                            ..
                        } = expression
                        {
                            if arguments.len() == 2
                                && snapshot
                                    .bit_vector_descriptor(*operation)
                                    .and_then(|d| d.operator)
                                    == Some(O::Ashr)
                                && self.closed(&arguments[1], control)?
                            {
                                if let Some(term) = self.path(
                                    snapshot,
                                    &arguments[0],
                                    &target,
                                    model,
                                    true,
                                    control,
                                    0,
                                )? {
                                    self.retain_candidate(
                                        snapshot,
                                        term,
                                        &bounds,
                                        sort,
                                        &mut proposed,
                                        control,
                                    )?;
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(proposed)
    }

    pub(super) fn extend(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        model: (&HashMap<Declaration, Value>, &HashMap<u32, Value>),
        lemma_budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if !self.captured {
            self.capture(snapshot, lowering, control)?;
        }
        let end = lowering.atoms.len();
        while self.next_atom < end && self.work < EVALUATION_NODES {
            let index = self.next_atom;
            self.next_atom += 1;
            let entry = &lowering.atoms[index];
            let &[sort] = entry.binders.as_ref() else {
                continue;
            };
            let proposed = self.path_candidates(snapshot, &entry.body, sort, model, control)?;
            for term in proposed {
                lowering.instantiate_with(AtomId(index as u32), &[term], lemma_budget, control)?;
            }
        }
        Ok(())
    }
}

impl Instances {
    /// [`Self::extend`] over the atoms `holds` marks, each once: under alternation only an atom
    /// that must hold needs its symbolic instances, and the others' only grow the ground search.
    pub(super) fn extend_holding(
        &mut self,
        snapshot: &mut QuerySnapshot,
        lowering: &mut Lowering,
        holds: &[bool],
        model: (&HashMap<Declaration, Value>, &HashMap<u32, Value>),
        lemma_budget: usize,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        if !self.captured {
            self.capture(snapshot, lowering, control)?;
        }
        for (index, &must) in holds.iter().enumerate() {
            if !must || self.work >= EVALUATION_NODES || !self.held.insert(index) {
                continue;
            }
            let entry = &lowering.atoms[index];
            let &[sort] = entry.binders.as_ref() else {
                continue;
            };
            let proposed = self.path_candidates(snapshot, &entry.body, sort, model, control)?;
            for term in proposed {
                lowering.instantiate_with(AtomId(index as u32), &[term], lemma_budget, control)?;
            }
        }
        Ok(())
    }
}

fn formula_sort(formula: &Formula) -> Option<Sort> {
    match formula {
        Formula::Ground { sort, .. }
        | Formula::Bound { sort, .. }
        | Formula::Witness { sort, .. } => Some(*sort),
        _ => None,
    }
}

#[cfg(test)]
#[path = "bit_vector_comparison_path_tests.rs"]
mod path_tests;
