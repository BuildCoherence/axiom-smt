use std::collections::{HashMap, HashSet};
use std::ops::Range;

use crate::check_control::CheckControl;
use crate::engine::datatype::signature::Constructor;
use crate::engine::datatype::signature::{DeclaredSort, Signature};
use crate::term::{Context, Declaration, Operator, Sort, Term};

pub(super) struct Input {
    pub(super) context: Context,
    pub(super) signature: Signature,
    pub(super) declared: Vec<DeclaredSort>,
    pub(super) assertions: Vec<Term>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Lemma {
    Disjoint {
        first: Term,
        second: Term,
    },
    Injective {
        first: Term,
        second: Term,
        field: usize,
    },
    Project {
        selector: Term,
        constructor: Term,
        field: usize,
    },
    Match {
        selector: Term,
        constructor: Term,
        field: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Literal {
    pub(super) equality: Term,
    pub(super) positive: bool,
}

pub(super) struct Witness {
    pub(super) lemma: Lemma,
    pub(super) clause: Vec<Literal>,
}

pub(super) struct Binding<'a> {
    source: &'a Input,
    reachable: HashSet<Term>,
    constructors: HashMap<Declaration, (usize, usize)>,
}

fn error(error: crate::term::TermError) -> String {
    format!("datatype binding: {error:?}")
}

impl<'a> Binding<'a> {
    pub(super) fn new(source: &'a Input, control: &CheckControl) -> Result<Self, String> {
        let context = &source.context;
        if source.signature.sorts.len() != source.declared.len() {
            return Err("datatype declarations differ from the signature".into());
        }
        let mut constructors = HashMap::new();
        let mut roles = HashSet::new();
        let mut sorts = HashSet::new();
        for (sort_index, (instance, declared)) in source
            .signature
            .sorts
            .iter()
            .zip(&source.declared)
            .enumerate()
        {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if !sorts.insert(instance.sort)
                || context.sort_name(instance.sort).map_err(error)?.is_none()
                || instance.sort != declared.sort
                || instance.constructors.is_empty()
                || instance.constructors.len() != declared.constructors.len()
            {
                return Err("datatype instance differs from its declaration".into());
            }
            for (constructor_index, (constructor, declared)) in instance
                .constructors
                .iter()
                .zip(&declared.constructors)
                .enumerate()
            {
                control.poll().map_err(|e| format!("{e:?}"))?;
                let head = context
                    .declaration(constructor.declaration)
                    .map_err(error)?;
                let tester = context.declaration(constructor.tester).map_err(error)?;
                if head.name != declared.name
                    || head.arguments != constructor.fields
                    || head.result != instance.sort
                    || declared.fields != constructor.fields.len()
                    || constructor.selectors.len() != constructor.fields.len()
                    || tester.arguments != [instance.sort]
                    || tester.result != context.bool_sort()
                    || !roles.insert(constructor.declaration)
                    || !roles.insert(constructor.tester)
                {
                    return Err("datatype constructor differs from its declaration".into());
                }
                for (&selector, &field) in constructor.selectors.iter().zip(&constructor.fields) {
                    control.poll().map_err(|e| format!("{e:?}"))?;
                    let declaration = context.declaration(selector).map_err(error)?;
                    if declaration.arguments != [instance.sort]
                        || declaration.result != field
                        || !roles.insert(selector)
                    {
                        return Err("datatype selector differs from its declaration".into());
                    }
                }
                constructors.insert(constructor.declaration, (sort_index, constructor_index));
            }
        }
        let mut pending = Vec::new();
        for &root in &source.assertions {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if context.term_sort(root).map_err(error)? != context.bool_sort() {
                return Err("an original assertion is not Boolean".into());
            }
            pending.push(root);
        }
        let mut reachable = HashSet::new();
        while let Some(term) = pending.pop() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if reachable.insert(term) {
                pending.extend(context.term(term).map_err(error)?.arguments());
            }
        }
        Ok(Self {
            source,
            reachable,
            constructors,
        })
    }

    fn constructor(&self, term: Term) -> Result<(usize, usize, &Constructor, Vec<Term>), String> {
        if !self.reachable.contains(&term) {
            return Err("a constructor is outside the original DAG".into());
        }
        let view = self.source.context.term(term).map_err(error)?;
        let Operator::Apply(head) = view.operator else {
            return Err("a constructor application expected".into());
        };
        let &(sort, index) = self
            .constructors
            .get(&head)
            .ok_or("a non-constructor head")?;
        let instance = &self.source.signature.sorts[sort];
        let constructor = &instance.constructors[index];
        let arguments: Vec<_> = view.arguments().collect();
        if view.sort != instance.sort || arguments.len() != constructor.fields.len() {
            return Err("a constructor application has another signature".into());
        }
        for (&argument, &field) in arguments.iter().zip(&constructor.fields) {
            if self.source.context.term_sort(argument).map_err(error)? != field {
                return Err("a constructor argument has another sort".into());
            }
        }
        Ok((sort, index, constructor, arguments))
    }

    pub(super) fn check(&self, witness: &Witness, control: &CheckControl) -> Result<(), String> {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let expected = match witness.lemma {
            Lemma::Disjoint { first, second } => {
                let (a_sort, a_index, _, _) = self.constructor(first)?;
                let (b_sort, b_index, _, _) = self.constructor(second)?;
                if a_sort != b_sort || a_index == b_index {
                    return Err("disjointness requires different constructors of one sort".into());
                }
                vec![(first, second, false)]
            }
            Lemma::Injective {
                first,
                second,
                field,
            } => {
                let (a_sort, a_index, _, a) = self.constructor(first)?;
                let (b_sort, b_index, _, b) = self.constructor(second)?;
                if a_sort != b_sort || a_index != b_index {
                    return Err("injectivity requires the same constructor instance".into());
                }
                let (&left, &right) = a
                    .get(field)
                    .zip(b.get(field))
                    .ok_or("an injectivity field outside the declaration")?;
                vec![(first, second, false), (left, right, true)]
            }
            Lemma::Project {
                selector,
                constructor,
                field,
            }
            | Lemma::Match {
                selector,
                constructor,
                field,
            } => {
                let (_, _, metadata, arguments) = self.constructor(constructor)?;
                let (&head, &argument) = metadata
                    .selectors
                    .get(field)
                    .zip(arguments.get(field))
                    .ok_or("a projection field outside the declaration")?;
                if !self.reachable.contains(&selector) {
                    return Err("a selector is outside the original DAG".into());
                }
                let view = self.source.context.term(selector).map_err(error)?;
                let actual: Vec<_> = view.arguments().collect();
                if view.operator != Operator::Apply(head)
                    || actual.len() != 1
                    || view.sort != metadata.fields[field]
                {
                    return Err("a selector does not match its constructor field".into());
                }
                if matches!(witness.lemma, Lemma::Project { .. }) {
                    if actual != [constructor] {
                        return Err("a matching projection lacks its constructor premise".into());
                    }
                    vec![(selector, argument, true)]
                } else {
                    if let Operator::Apply(actual_head) =
                        self.source.context.term(actual[0]).map_err(error)?.operator
                    {
                        if self.constructors.contains_key(&actual_head)
                            && actual_head != metadata.declaration
                        {
                            return Err(
                                "a wrong-constructor selector has no matching projection".into()
                            );
                        }
                    }
                    vec![(actual[0], constructor, false), (selector, argument, true)]
                }
            }
        };
        if witness.clause.len() != expected.len() {
            return Err("a datatype clause has missing or extra literals".into());
        }
        for (actual, (left, right, positive)) in witness.clause.iter().zip(expected) {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let view = self.source.context.term(actual.equality).map_err(error)?;
            let arguments: Vec<_> = view.arguments().collect();
            if actual.positive != positive
                || view.operator != Operator::Equal
                || view.sort != self.source.context.bool_sort()
                || !(arguments == [left, right] || arguments == [right, left])
            {
                return Err(
                    "a datatype clause differs from its re-derived signed equalities".into(),
                );
            }
        }
        Ok(())
    }

    pub(super) fn codes(&self, control: &CheckControl) -> Result<Codes, String> {
        let mut terms: Vec<_> = self.reachable.iter().copied().collect();
        terms.sort_unstable_by_key(|term| term.identity_key());
        let mut counts: HashMap<Sort, usize> = self
            .source
            .signature
            .sorts
            .iter()
            .map(|instance| (instance.sort, 0))
            .collect();
        for &term in &terms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let sort = self.source.context.term_sort(term).map_err(error)?;
            if self
                .source
                .context
                .sort_name(sort)
                .map_err(error)?
                .is_some()
            {
                *counts.entry(sort).or_default() += 1;
            }
        }
        let mut counts: Vec<_> = counts.into_iter().collect();
        counts.sort_unstable_by_key(|(sort, _)| sort.identity_key());
        let mut ranges = Vec::new();
        let mut next = 0usize;
        for (sort, count) in counts {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let end = next
                .checked_add(count.max(1))
                .ok_or("datatype code capacity overflow")?;
            ranges.push((sort, next..end));
            next = end;
        }
        let width = code_width(next);
        let mut positions: HashMap<_, _> = ranges
            .iter()
            .map(|(sort, range)| (*sort, range.start))
            .collect();
        let mut slots = HashMap::new();
        for term in terms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let sort = self.source.context.term_sort(term).map_err(error)?;
            if let Some(position) = positions.get_mut(&sort) {
                slots.insert(term, *position);
                *position += 1;
            }
        }
        Ok(Codes {
            width,
            ranges,
            slots,
        })
    }
}

fn code_width(capacity: usize) -> u32 {
    (usize::BITS - capacity.saturating_sub(1).leading_zeros()).max(1)
}

pub(super) struct Codes {
    width: u32,
    ranges: Vec<(Sort, Range<usize>)>,
    slots: HashMap<Term, usize>,
}

impl Codes {
    pub(super) fn width(&self) -> u32 {
        self.width
    }

    #[cfg(test)]
    pub(super) fn slot(&self, term: Term) -> Option<usize> {
        self.slots.get(&term).copied()
    }

    #[cfg(test)]
    pub(super) fn range(&self, sort: Sort) -> Option<Range<usize>> {
        self.ranges
            .iter()
            .find(|(candidate, _)| *candidate == sort)
            .map(|(_, range)| range.clone())
    }

    pub(super) fn check(
        &self,
        binding: &Binding<'_>,
        control: &CheckControl,
    ) -> Result<(), String> {
        let expected = binding.codes(control)?;
        if self.width != expected.width
            || self.ranges != expected.ranges
            || self.slots != expected.slots
        {
            return Err("datatype code allocation differs from the original DAG".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
