use std::collections::HashMap;

use crate::check_control::{CheckControl, ResourceKind};
use crate::query::{CheckLimits, Logic, QueryCaptureIdentity, QuerySnapshot, SessionConfig};
use crate::session::{CheckedQuantifiedBvGround, Session};
use crate::term::{Declaration, Operator, Sort, SortDescriptor, Term};

pub(crate) struct Refutation {
    capture: QueryCaptureIdentity,
    _session: Session,
    encoded: QuerySnapshot,
    receipt: CheckedQuantifiedBvGround,
}

impl Refutation {
    pub(crate) fn refutes(&self, snapshot: &QuerySnapshot) -> bool {
        self.capture.same_capture(snapshot)
            && snapshot.original_view().is_ok()
            && self.encoded.original_view().is_ok()
            && self.receipt.matches(&self.encoded)
    }
}

#[derive(Clone, Copy)]
enum Image {
    Boolean,
    Word(u32),
}

struct Plan {
    sorts: HashMap<Sort, Image>,
}

fn allocation<T>(
    result: Result<T, std::collections::TryReserveError>,
    control: &CheckControl,
) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(_) => {
            let _ = control.exhaust(ResourceKind::Memory);
            None
        }
    }
}

impl Plan {
    fn image(&self, source: &QuerySnapshot, sort: Sort) -> Option<Image> {
        match source.sort_descriptor(sort)? {
            SortDescriptor::Boolean if sort == source.bool_sort() => Some(Image::Boolean),
            SortDescriptor::BitVector(width) => Some(Image::Word(width.get())),
            SortDescriptor::Uninterpreted(_) => self.sorts.get(&sort).copied(),
            _ => None,
        }
    }

    fn read(source: &QuerySnapshot, control: &CheckControl) -> Option<Self> {
        if source.config().logic != Logic::QfUfBv
            || source.is_quantified()
            || !source.captured_arrays().is_empty()
            || !source.assumptions().is_empty()
        {
            return None;
        }
        source.original_view().ok()?;
        let mut sorts = HashMap::new();
        let mut counts = HashMap::<Sort, usize>::new();
        for (sort, _) in source.live_sorts() {
            control.poll().ok()?;
            let image = match source.sort_descriptor(sort)? {
                SortDescriptor::Boolean if sort == source.bool_sort() => Image::Boolean,
                SortDescriptor::BitVector(width) => Image::Word(width.get()),
                SortDescriptor::Uninterpreted(_) => {
                    allocation(counts.try_reserve(1), control)?;
                    counts.insert(sort, 0);
                    continue;
                }
                _ => return None,
            };
            allocation(sorts.try_reserve(1), control)?;
            sorts.insert(sort, image);
        }
        if counts.is_empty() {
            return None;
        }
        for (_, declaration) in source.live_declarations() {
            control.poll().ok()?;
            if let Some(count) = counts.get_mut(&declaration.result) {
                if !declaration.arguments.is_empty() {
                    return None;
                }
                *count = count.checked_add(1)?;
            }
            for sort in declaration
                .arguments
                .iter()
                .chain(std::iter::once(&declaration.result))
            {
                control.poll().ok()?;
                match source.sort_descriptor(*sort)? {
                    SortDescriptor::Boolean if *sort == source.bool_sort() => {}
                    SortDescriptor::BitVector(_) => {}
                    SortDescriptor::Uninterpreted(_) if counts.contains_key(sort) => {}
                    _ => return None,
                }
            }
        }
        for (sort, count) in counts {
            control.poll().ok()?;
            let width = (usize::BITS - count.saturating_sub(1).leading_zeros()).max(1);
            allocation(sorts.try_reserve(1), control)?;
            sorts.insert(sort, Image::Word(width));
        }
        Some(Self { sorts })
    }
}

enum Work {
    Enter(Term, usize),
    Build(Term, usize),
}

struct Builder<'a> {
    source: &'a QuerySnapshot,
    plan: Plan,
    session: Session,
    sorts: HashMap<Sort, Sort>,
    declarations: HashMap<Declaration, Declaration>,
    terms: HashMap<Term, (Term, usize)>,
}

fn depth(at: usize, height: usize) -> Option<()> {
    (at.checked_add(height)?.checked_sub(1)? <= super::quantified_eval::bit_vector::MAX_DEPTH)
        .then_some(())
}

impl Builder<'_> {
    fn sort(&mut self, sort: Sort, control: &CheckControl) -> Option<Sort> {
        control.poll().ok()?;
        if let Some(&mapped) = self.sorts.get(&sort) {
            return Some(mapped);
        }
        let mapped = match self.plan.image(self.source, sort)? {
            Image::Boolean => self.session.bool_sort(),
            Image::Word(width) => self.session.bit_vector_sort(width).ok()?,
        };
        allocation(self.sorts.try_reserve(1), control)?;
        self.sorts.insert(sort, mapped);
        Some(mapped)
    }

    fn declaration(&mut self, source: Declaration, control: &CheckControl) -> Option<Declaration> {
        control.poll().ok()?;
        if let Some(&mapped) = self.declarations.get(&source) {
            return Some(mapped);
        }
        let signature = self.source.declaration(source)?;
        let mut arguments = Vec::new();
        allocation(arguments.try_reserve(signature.arguments.len()), control)?;
        for &sort in &signature.arguments {
            arguments.push(self.sort(sort, control)?);
        }
        let result = self.sort(signature.result, control)?;
        let name = format!("@finite-domain{}", self.declarations.len());
        let mapped = self.session.declare(name, &arguments, result).ok()?;
        allocation(self.declarations.try_reserve(1), control)?;
        self.declarations.insert(source, mapped);
        Some(mapped)
    }

    fn term(&mut self, root: Term, control: &CheckControl) -> Option<Term> {
        let source = self.source;
        let mut work = Vec::new();
        allocation(work.try_reserve(1), control)?;
        work.push(Work::Enter(root, 1));
        while let Some(task) = work.pop() {
            control.poll().ok()?;
            match task {
                Work::Enter(term, at) => {
                    depth(at, 1)?;
                    if let Some(&(_, height)) = self.terms.get(&term) {
                        depth(at, height)?;
                        continue;
                    }
                    let node = source.term(term)?;
                    self.plan.image(source, node.sort)?;
                    allocation(
                        work.try_reserve(node.arguments.len().checked_add(1)?),
                        control,
                    )?;
                    work.push(Work::Build(term, at));
                    for &child in node.arguments.iter().rev() {
                        work.push(Work::Enter(child, at.checked_add(1)?));
                    }
                }
                Work::Build(term, at) => {
                    let node = source.term(term)?;
                    let mut arguments = Vec::new();
                    allocation(arguments.try_reserve(node.arguments.len()), control)?;
                    let mut height = 1;
                    for child in &node.arguments {
                        control.poll().ok()?;
                        let &(mapped, child_height) = self.terms.get(child)?;
                        height = height.max(child_height.checked_add(1)?);
                        arguments.push(mapped);
                    }
                    depth(at, height)?;
                    let mapped = match node.operator {
                        Operator::Apply(declaration) => {
                            let signature = source.declaration(declaration)?;
                            if signature.result != node.sort
                                || signature.arguments.len() != node.arguments.len()
                            {
                                return None;
                            }
                            for (&child, &sort) in node.arguments.iter().zip(&signature.arguments) {
                                control.poll().ok()?;
                                if source.term(child)?.sort != sort {
                                    return None;
                                }
                            }
                            let declaration = self.declaration(declaration, control)?;
                            self.session.apply(declaration, &arguments).ok()?
                        }
                        Operator::BitVector(operation) => {
                            if !matches!(
                                source.sort_descriptor(node.sort),
                                Some(SortDescriptor::Boolean | SortDescriptor::BitVector(_))
                            ) {
                                return None;
                            }
                            for &child in &node.arguments {
                                control.poll().ok()?;
                                source.bit_vector_width(source.term(child)?.sort)?;
                            }
                            self.session
                                .copy_bit_vector_operation(source, operation, &arguments)
                                .ok()?
                        }
                        Operator::Equal | Operator::Distinct => {
                            let sort = source.term(*node.arguments.first()?)?.sort;
                            if node.sort != source.bool_sort() {
                                return None;
                            }
                            for &child in &node.arguments {
                                control.poll().ok()?;
                                if source.term(child)?.sort != sort {
                                    return None;
                                }
                            }
                            self.session.construct(node.operator, &arguments).ok()?
                        }
                        Operator::Ite => {
                            let [condition, left, right] = node.arguments.as_slice() else {
                                return None;
                            };
                            if source.term(*condition)?.sort != source.bool_sort()
                                || source.term(*left)?.sort != node.sort
                                || source.term(*right)?.sort != node.sort
                            {
                                return None;
                            }
                            self.session.construct(node.operator, &arguments).ok()?
                        }
                        Operator::BoolConst(_)
                        | Operator::Not
                        | Operator::And
                        | Operator::Or
                        | Operator::Xor
                        | Operator::Implies => {
                            if node.sort != source.bool_sort() {
                                return None;
                            }
                            for &child in &node.arguments {
                                control.poll().ok()?;
                                if source.term(child)?.sort != source.bool_sort() {
                                    return None;
                                }
                            }
                            self.session.construct(node.operator, &arguments).ok()?
                        }
                    };
                    if self.session.term_sort(mapped).ok()? != self.sort(node.sort, control)? {
                        return None;
                    }
                    allocation(self.terms.try_reserve(1), control)?;
                    self.terms.insert(term, (mapped, height));
                }
            }
        }
        self.terms.get(&root).map(|&(term, _)| term)
    }
}

pub(crate) fn refute(source: &QuerySnapshot, control: &CheckControl) -> Option<Refutation> {
    let plan = Plan::read(source, control)?;
    let config = SessionConfig {
        logic: Logic::QfUfBv,
        ..Default::default()
    };
    let session = match control.runtime() {
        Some(runtime) => Session::try_with_runtime(config, runtime),
        None => Session::try_with_config(config),
    }
    .ok()?;
    let mut builder = Builder {
        source,
        plan,
        session,
        sorts: HashMap::new(),
        declarations: HashMap::new(),
        terms: HashMap::new(),
    };
    for assertion in source.assertions() {
        control.poll().ok()?;
        let term = builder.term(assertion.term, control)?;
        builder.session.assert(term, None).ok()?;
    }
    source.original_view().ok()?;
    let encoded = builder
        .session
        .prepare_query(
            &[],
            CheckLimits {
                timeout: control.remaining(),
                cancellation: control.cancellation(),
            },
        )
        .ok()?;
    let receipt = CheckedQuantifiedBvGround::check(&encoded, control)?;
    let refutation = Refutation {
        capture: source.capture_identity(),
        _session: builder.session,
        encoded,
        receipt,
    };
    refutation.refutes(source).then_some(refutation)
}

#[cfg(test)]
mod tests;
