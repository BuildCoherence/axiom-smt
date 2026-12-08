use super::super::{authenticated_block, original_view, SampledInstanceClaim};
use super::{Ground, Meter, Refusal, Verdict};
use crate::certify::bv_eval::{Value, Word};
use crate::check_control::ResourceKind;
use crate::query::quantified::OriginalQueryView;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind};
use crate::term::{Operator, Sort, SortDescriptor, Term};
use std::collections::HashMap;

struct SourceNode {
    kind: OriginalKind,
    sort: Sort,
    arguments: Vec<OriginalFormulaRef>,
}

enum Work {
    Enter(OriginalFormulaRef, usize),
    Build(OriginalFormulaRef, usize),
}

fn malformed() -> Verdict {
    Verdict::Refused(Refusal::IllFormedFact)
}

fn memory(meter: &Meter<'_>) -> Verdict {
    Verdict::Stopped(meter.control.exhaust(ResourceKind::Memory).unwrap_err())
}

fn depth(depth: usize, height: usize) -> Result<(), Verdict> {
    if depth
        .checked_add(height)
        .and_then(|end| end.checked_sub(1))
        .is_none_or(|end| end > crate::certify::quantified_eval::bit_vector::MAX_DEPTH)
    {
        return Err(Verdict::Refused(Refusal::DepthOverflow));
    }
    Ok(())
}

impl Ground<'_> {
    pub(super) fn sampled(
        &mut self,
        claim: &SampledInstanceClaim,
        meter: &mut Meter<'_>,
    ) -> Result<Term, Verdict> {
        super::super::sampled_instance(self.snapshot, claim, meter)?;
        let snapshot = self.snapshot;
        let view = original_view(snapshot)?;
        let (_, block) = authenticated_block(&view, claim.assertion_id, &claim.block)?;
        let [body] = block.arguments else {
            return Err(malformed());
        };
        let mut bound = Vec::new();
        bound
            .try_reserve(claim.vector.len())
            .map_err(|_| memory(meter))?;
        for (value, &sort) in claim.vector.iter().zip(block.binders) {
            meter.charge(1)?;
            let term = self.sample_value(value)?;
            if self.session.term_sort(term).map_err(|_| malformed())? != self.sample_sort(sort)? {
                return Err(malformed());
            }
            bound.push(term);
        }
        let term = self.sample_body(
            &view,
            OriginalFormulaRef::Syntax(*body),
            block.binders,
            &bound,
            meter,
        )?;
        if self.session.term_sort(term).map_err(|_| malformed())? != self.session.bool_sort() {
            return Err(malformed());
        }
        Ok(term)
    }

    fn sample_sort(&mut self, sort: Sort) -> Result<Sort, Verdict> {
        match self.snapshot.sort_descriptor(sort) {
            Some(SortDescriptor::Boolean | SortDescriptor::BitVector(_)) => self.sort(sort),
            _ => Err(malformed()),
        }
    }

    fn sample_value(&mut self, value: &Value) -> Result<Term, Verdict> {
        match value {
            Value::Bool(value) => self.session.bool_const(*value),
            Value::Word(word) => {
                let integer = match word {
                    Word::Narrow { bits, .. } => rug::Integer::from(*bits),
                    Word::Wide { value, .. } => value.clone(),
                };
                Word::try_from_int(word.width(), integer.clone()).map_err(|_| malformed())?;
                self.session
                    .bit_vector_literal(&integer.to_string(), word.width())
            }
        }
        .map_err(|_| malformed())
    }

    fn sample_node(
        &self,
        view: &OriginalQueryView<'_>,
        reference: OriginalFormulaRef,
        meter: &Meter<'_>,
    ) -> Result<SourceNode, Verdict> {
        let mut arguments = Vec::new();
        let (kind, sort) = match reference {
            OriginalFormulaRef::Syntax(id) => {
                let node = view.node(id).map_err(|_| malformed())?;
                if !node.binders.is_empty()
                    || matches!(node.kind, OriginalKind::Forall | OriginalKind::Exists)
                {
                    return Err(malformed());
                }
                arguments
                    .try_reserve(node.arguments.len())
                    .map_err(|_| memory(meter))?;
                arguments.extend(
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax),
                );
                (node.kind, node.sort)
            }
            OriginalFormulaRef::Ground(term) => {
                let node = self.snapshot.term(term).ok_or_else(malformed)?;
                arguments
                    .try_reserve(node.arguments.len())
                    .map_err(|_| memory(meter))?;
                arguments.extend(
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Ground),
                );
                (OriginalKind::Ground(node.operator), node.sort)
            }
        };
        Ok(SourceNode {
            kind,
            sort,
            arguments,
        })
    }

    fn sample_body(
        &mut self,
        view: &OriginalQueryView<'_>,
        root: OriginalFormulaRef,
        binders: &[Sort],
        bound: &[Term],
        meter: &mut Meter<'_>,
    ) -> Result<Term, Verdict> {
        let mut work = Vec::new();
        work.try_reserve(1).map_err(|_| memory(meter))?;
        work.push(Work::Enter(root, 1));
        let mut cache = HashMap::<OriginalFormulaRef, (Term, usize)>::new();
        while let Some(task) = work.pop() {
            meter.charge(1)?;
            match task {
                Work::Enter(reference, at) => {
                    depth(at, 1)?;
                    if let Some(&(_, height)) = cache.get(&reference) {
                        depth(at, height)?;
                        continue;
                    }
                    let node = self.sample_node(view, reference, meter)?;
                    self.sample_sort(node.sort)?;
                    if let OriginalKind::Bound(index) = node.kind {
                        let offset = usize::try_from(index)
                            .ok()
                            .and_then(|i| i.checked_add(1))
                            .ok_or_else(malformed)?;
                        let position = bound.len().checked_sub(offset).ok_or_else(malformed)?;
                        if !node.arguments.is_empty() || binders[position] != node.sort {
                            return Err(malformed());
                        }
                        cache.try_reserve(1).map_err(|_| memory(meter))?;
                        cache.insert(reference, (bound[position], 1));
                        continue;
                    }
                    work.try_reserve(node.arguments.len() + 1)
                        .map_err(|_| memory(meter))?;
                    work.push(Work::Build(reference, at));
                    work.extend(
                        node.arguments
                            .iter()
                            .rev()
                            .copied()
                            .map(|child| Work::Enter(child, at + 1)),
                    );
                }
                Work::Build(reference, at) => {
                    let node = self.sample_node(view, reference, meter)?;
                    let (term, height) = self.sample_operation(&node, &cache, meter)?;
                    depth(at, height)?;
                    cache.try_reserve(1).map_err(|_| memory(meter))?;
                    cache.insert(reference, (term, height));
                }
            }
        }
        cache
            .get(&root)
            .map(|&(term, _)| term)
            .ok_or_else(malformed)
    }

    fn sample_operation(
        &mut self,
        node: &SourceNode,
        cache: &HashMap<OriginalFormulaRef, (Term, usize)>,
        meter: &Meter<'_>,
    ) -> Result<(Term, usize), Verdict> {
        let mut arguments = Vec::new();
        arguments
            .try_reserve(node.arguments.len())
            .map_err(|_| memory(meter))?;
        let mut height = 1;
        for child in &node.arguments {
            let &(term, child_height) = cache.get(child).ok_or_else(malformed)?;
            height = height.max(child_height + 1);
            arguments.push(term);
        }
        let OriginalKind::Ground(operator) = node.kind else {
            return Err(malformed());
        };
        let term = match operator {
            Operator::Apply(declaration) => {
                let signature = self
                    .snapshot
                    .declaration(declaration)
                    .ok_or_else(malformed)?;
                if !signature.arguments.is_empty()
                    || !arguments.is_empty()
                    || signature.result != node.sort
                {
                    return Err(malformed());
                }
                let mapped = self.declaration(declaration)?;
                self.session.apply(mapped, &arguments)
            }
            Operator::BitVector(operation) => {
                self.session
                    .copy_bit_vector_operation(self.snapshot, operation, &arguments)
            }
            other => self.session.construct(other, &arguments),
        }
        .map_err(|_| malformed())?;
        if self.session.term_sort(term).map_err(|_| malformed())? != self.sample_sort(node.sort)? {
            return Err(malformed());
        }
        Ok((term, height))
    }
}
