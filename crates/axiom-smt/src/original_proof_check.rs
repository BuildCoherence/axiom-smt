use std::collections::{HashMap, HashSet};

use crate::check_control::{CheckControl, ProducerFailure};
use crate::definition::{core_arity, Definition, DefinitionId, TemplateOperator};
use crate::elaboration::{BindingId, DefinitionExpansion, ElaboratedTerm};
use crate::query::QuerySnapshot;
use crate::reader::{SExpr, SExprKind, SourceSpan, Token, TokenKind};
use crate::session::AssertionId;
use crate::term::{Arity, Operator, Sort, Term};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SourceError {
    MissingAssertion,
    MissingAssumption,
    InvalidSource,
    InvalidDefinition,
    InvalidWitness,
}

type SourceResult<T> = Result<T, ProducerFailure<SourceError>>;

fn poll(control: Option<&CheckControl>) -> SourceResult<()> {
    match control {
        Some(control) => control.poll().map_err(ProducerFailure::Stopped),
        None => Ok(()),
    }
}

fn find_controlled<I, F>(
    items: I,
    control: Option<&CheckControl>,
    mut matches: F,
) -> SourceResult<Option<I::Item>>
where
    I: IntoIterator,
    F: FnMut(&I::Item) -> bool,
{
    for item in items {
        poll(control)?;
        if matches(&item) {
            return Ok(Some(item));
        }
    }
    Ok(None)
}

fn all_used(items: &[bool], control: Option<&CheckControl>) -> SourceResult<bool> {
    for &used in items {
        poll(control)?;
        if !used {
            return Ok(false);
        }
    }
    Ok(true)
}

fn uncontrolled<T>(result: SourceResult<T>) -> Result<T, SourceError> {
    match result {
        Ok(value) => Ok(value),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled source replay cannot stop"),
    }
}

pub(crate) fn check_assertion(
    snapshot: &QuerySnapshot,
    id: AssertionId,
) -> Result<(), SourceError> {
    uncontrolled(check_assertion_inner(snapshot, id, None))
}

pub(crate) fn check_assertion_controlled(
    snapshot: &QuerySnapshot,
    id: AssertionId,
    control: &CheckControl,
) -> SourceResult<()> {
    check_assertion_inner(snapshot, id, Some(control))
}

fn check_assertion_inner(
    snapshot: &QuerySnapshot,
    id: AssertionId,
    control: Option<&CheckControl>,
) -> SourceResult<()> {
    poll(control)?;
    let mut match_assertion = None;
    for assertion in snapshot.assertions() {
        poll(control)?;
        if assertion.id == id {
            match_assertion = Some(assertion);
            break;
        }
    }
    let assertion = match_assertion.ok_or(SourceError::MissingAssertion)?;
    poll(control)?;
    require_bool(snapshot, assertion.term)?;
    match snapshot.assertion_source(id) {
        Some(source) => {
            let source_matches = assertion.source() == Some(source);
            poll(control)?;
            if !source_matches || source.term != assertion.term {
                return Err(SourceError::InvalidSource.into());
            }
            SourceCheck::new_with_control(snapshot, source, control)?
                .check_assertion(assertion.original_name.as_deref())
        }
        None if assertion.source().is_none() => Ok(()),
        None => Err(SourceError::InvalidSource.into()),
    }
}

pub(crate) fn check_assumption(
    snapshot: &QuerySnapshot,
    ordinal: usize,
) -> Result<(), SourceError> {
    uncontrolled(check_assumption_inner(snapshot, ordinal, None))
}

pub(crate) fn check_assumption_controlled(
    snapshot: &QuerySnapshot,
    ordinal: usize,
    control: &CheckControl,
) -> SourceResult<()> {
    check_assumption_inner(snapshot, ordinal, Some(control))
}

fn check_assumption_inner(
    snapshot: &QuerySnapshot,
    ordinal: usize,
    control: Option<&CheckControl>,
) -> SourceResult<()> {
    poll(control)?;
    let assumption = snapshot
        .assumptions()
        .get(ordinal)
        .ok_or(SourceError::MissingAssumption)?;
    require_bool(snapshot, assumption.atom)?;
    if assumption.negated {
        require_node(snapshot, assumption.term, Operator::Not, &[assumption.atom])?;
    } else if assumption.term != assumption.atom {
        return Err(SourceError::InvalidSource.into());
    }
    if let Some(source) = snapshot.assumption_source(ordinal) {
        if source.term != assumption.term {
            return Err(SourceError::InvalidSource.into());
        }
        let (name, negated) = source
            .assumption_symbol()
            .ok_or(SourceError::InvalidSource)?;
        if negated != assumption.negated {
            return Err(SourceError::InvalidSource.into());
        }
        let mut check = SourceCheck::new_with_control(snapshot, source, control)?;
        let result = check.eval(&source.original, 0)?;
        if result != source.term {
            return Err(SourceError::InvalidSource.into());
        }
        let atom_form = if negated {
            let SExprKind::List(items) = &source.original.kind else {
                return Err(SourceError::InvalidSource.into());
            };
            &items[1]
        } else {
            &source.original
        };
        if check.step_term(&atom_form.span)? != assumption.atom
            || !check.symbol_is_nullary_boolean(name, &atom_form.span)?
        {
            return Err(SourceError::InvalidSource.into());
        }
        check.finish()
    } else {
        let node = snapshot
            .term(assumption.atom)
            .ok_or(SourceError::InvalidSource)?;
        let Operator::Apply(declaration) = node.operator else {
            return Err(SourceError::InvalidSource.into());
        };
        if !node.arguments.is_empty()
            || !snapshot.declaration(declaration).is_some_and(|view| {
                view.arguments.is_empty() && view.result == snapshot.bool_sort()
            })
        {
            return Err(SourceError::InvalidSource.into());
        }
        Ok(())
    }
}

fn require_bool(snapshot: &QuerySnapshot, term: Term) -> Result<(), SourceError> {
    if snapshot.term(term).map(|node| node.sort) == Some(snapshot.bool_sort()) {
        Ok(())
    } else {
        Err(SourceError::InvalidSource)
    }
}

fn require_node(
    snapshot: &QuerySnapshot,
    term: Term,
    operator: Operator,
    arguments: &[Term],
) -> Result<Sort, SourceError> {
    uncontrolled(require_node_inner(
        snapshot, term, operator, arguments, None,
    ))
}

fn require_node_inner(
    snapshot: &QuerySnapshot,
    term: Term,
    operator: Operator,
    arguments: &[Term],
    control: Option<&CheckControl>,
) -> SourceResult<Sort> {
    poll(control)?;
    let node = snapshot.term(term).ok_or(SourceError::InvalidWitness)?;
    if node.operator != operator || !terms_equal(&node.arguments, arguments, control)? {
        return Err(SourceError::InvalidWitness.into());
    }
    let mut sorts = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        poll(control)?;
        sorts.push(
            snapshot
                .term(argument)
                .ok_or(SourceError::InvalidWitness)?
                .sort,
        );
    }
    if infer_sort_inner(snapshot, operator, &sorts, control)? != node.sort {
        return Err(SourceError::InvalidWitness.into());
    }
    Ok(node.sort)
}

fn terms_equal(
    left: &[Term],
    right: &[Term],
    control: Option<&CheckControl>,
) -> SourceResult<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (&left, &right) in left.iter().zip(right) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn sorts_equal(
    left: &[Sort],
    right: &[Sort],
    control: Option<&CheckControl>,
) -> SourceResult<bool> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (&left, &right) in left.iter().zip(right) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn all_sorts(sorts: &[Sort], expected: Sort, control: Option<&CheckControl>) -> SourceResult<bool> {
    for &sort in sorts {
        poll(control)?;
        if sort != expected {
            return Ok(false);
        }
    }
    Ok(true)
}

fn infer_sort_inner(
    snapshot: &QuerySnapshot,
    operator: Operator,
    sorts: &[Sort],
    control: Option<&CheckControl>,
) -> SourceResult<Sort> {
    poll(control)?;
    let boolean = snapshot.bool_sort();
    let valid = match operator {
        Operator::BitVector(_) => false,
        Operator::BoolConst(_) => sorts.is_empty(),
        Operator::Apply(declaration) => {
            let view = snapshot
                .declaration(declaration)
                .ok_or(SourceError::InvalidWitness)?;
            return sorts_equal(&view.arguments, sorts, control)?
                .then_some(view.result)
                .ok_or(SourceError::InvalidWitness.into());
        }
        Operator::Not => sorts_equal(sorts, &[boolean], control)?,
        Operator::And | Operator::Or | Operator::Xor | Operator::Implies => {
            sorts.len() >= 2 && all_sorts(sorts, boolean, control)?
        }
        Operator::Equal | Operator::Distinct => {
            sorts.len() >= 2 && all_sorts(sorts, sorts[0], control)?
        }
        Operator::Ite => {
            if sorts.len() == 3 && sorts[0] == boolean && sorts[1] == sorts[2] {
                return Ok(sorts[1]);
            }
            false
        }
    };
    valid
        .then_some(boolean)
        .ok_or(SourceError::InvalidWitness.into())
}

fn symbol(form: &SExpr) -> Option<&Token> {
    let SExprKind::Atom(token) = &form.kind else {
        return None;
    };
    matches!(
        token.kind,
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    )
    .then_some(token)
}

fn arity_valid(arity: Arity, actual: usize) -> bool {
    match arity {
        Arity::Exact(expected) => actual == expected,
        Arity::AtLeast(expected) => actual >= expected,
    }
}

struct SourceCheck<'a> {
    snapshot: &'a QuerySnapshot,
    source: &'a ElaboratedTerm,
    control: Option<&'a CheckControl>,
    step: usize,
    used_declarations: Vec<bool>,
    used_bindings: Vec<bool>,
    used_substitutions: Vec<bool>,
    used_expansions: Vec<bool>,
    next_expansion: usize,
    completed_expansions: usize,
    environment: HashMap<String, Vec<(BindingId, Term)>>,
    checked_definitions: HashSet<DefinitionId>,
    active_definitions: HashSet<DefinitionId>,
}

enum SourceFrame<'a> {
    Visit(&'a SExpr),
    Call {
        form: &'a SExpr,
        head: &'a Token,
        items: &'a [SExpr],
        next: usize,
        arguments: Vec<Term>,
        sources: Vec<SourceSpan>,
    },
    Let {
        form: &'a SExpr,
        pairs: &'a [SExpr],
        body: &'a SExpr,
        next: usize,
        seen: HashSet<String>,
        additions: Vec<(String, BindingId, Term)>,
        phase: LetPhase,
    },
}

enum LetPhase {
    Pair,
    Value,
    Body,
}

enum DefinitionFrame<'a> {
    Enter(&'a Definition),
    Walk(&'a Definition, usize),
}

struct ExpansionFrame {
    index: usize,
    expansion: DefinitionExpansion,
    terms: Vec<Term>,
    substitution: usize,
    next_node: usize,
    pending: bool,
}

impl<'a> SourceCheck<'a> {
    #[cfg(test)]
    fn new(snapshot: &'a QuerySnapshot, source: &'a ElaboratedTerm) -> SourceResult<Self> {
        Self::new_with_control(snapshot, source, None)
    }

    fn new_with_control(
        snapshot: &'a QuerySnapshot,
        source: &'a ElaboratedTerm,
        control: Option<&'a CheckControl>,
    ) -> SourceResult<Self> {
        poll(control)?;
        let authentic = match control {
            Some(control) => source
                .authentic_for_snapshot_controlled(snapshot.owner(), snapshot.generation(), control)
                .map_err(ProducerFailure::Stopped)?,
            None => source.authentic_for_snapshot(snapshot.owner(), snapshot.generation()),
        };
        poll(control)?;
        if !authentic {
            return Err(SourceError::InvalidSource.into());
        }
        Ok(Self::unsealed_with_control(snapshot, source, control))
    }

    #[cfg(test)]
    fn unsealed(snapshot: &'a QuerySnapshot, source: &'a ElaboratedTerm) -> Self {
        Self::unsealed_with_control(snapshot, source, None)
    }

    fn unsealed_with_control(
        snapshot: &'a QuerySnapshot,
        source: &'a ElaboratedTerm,
        control: Option<&'a CheckControl>,
    ) -> Self {
        Self {
            snapshot,
            source,
            control,
            step: 0,
            used_declarations: vec![false; source.declarations.len()],
            used_bindings: vec![false; source.bindings.len()],
            used_substitutions: vec![false; source.substitutions.len()],
            used_expansions: vec![false; source.expansions.len()],
            next_expansion: 0,
            completed_expansions: 0,
            environment: HashMap::new(),
            checked_definitions: HashSet::new(),
            active_definitions: HashSet::new(),
        }
    }

    fn poll(&self) -> SourceResult<()> {
        poll(self.control)
    }

    fn check_assertion(&mut self, name: Option<&str>) -> SourceResult<()> {
        self.poll()?;
        let body = match name {
            Some(name) => {
                let SExprKind::List(items) = &self.source.original.kind else {
                    return Err(SourceError::InvalidSource.into());
                };
                if items.len() != 4
                    || !matches!(&items[0].kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "!")
                    || !matches!(&items[2].kind, SExprKind::Atom(token) if token.kind == TokenKind::Keyword && token.text == ":named")
                    || symbol(&items[3]).map(|token| token.text.as_str()) != Some(name)
                {
                    return Err(SourceError::InvalidSource.into());
                }
                &items[1]
            }
            None => {
                if matches!(&self.source.original.kind, SExprKind::List(items) if matches!(items.first().map(|item| &item.kind), Some(SExprKind::Atom(token)) if token.kind == TokenKind::Reserved && token.text == "!"))
                {
                    return Err(SourceError::InvalidSource.into());
                }
                &self.source.original
            }
        };
        if self.eval(body, 0)? != self.source.term {
            return Err(SourceError::InvalidSource.into());
        }
        self.finish()
    }

    fn finish(&self) -> SourceResult<()> {
        self.poll()?;
        if self.step == self.source.steps.len()
            && all_used(&self.used_declarations, self.control)?
            && all_used(&self.used_bindings, self.control)?
            && all_used(&self.used_substitutions, self.control)?
            && all_used(&self.used_expansions, self.control)?
            && self.next_expansion == self.source.expansions.len()
            && self.completed_expansions == self.source.expansions.len()
            && self.environment.is_empty()
        {
            Ok(())
        } else {
            Err(SourceError::InvalidWitness.into())
        }
    }

    fn step_term(&self, span: &SourceSpan) -> SourceResult<Term> {
        find_controlled(self.source.steps.iter().rev(), self.control, |step| {
            step.source == *span
        })?
        .map(|step| step.term)
        .ok_or(SourceError::InvalidWitness.into())
    }

    fn consume(&mut self, span: &SourceSpan, term: Term) -> SourceResult<Term> {
        self.poll()?;
        let step = self
            .source
            .steps
            .get(self.step)
            .ok_or(SourceError::InvalidWitness)?;
        if step.source != *span || step.term != term {
            return Err(SourceError::InvalidWitness.into());
        }
        self.step += 1;
        Ok(term)
    }

    fn construct(
        &mut self,
        span: &SourceSpan,
        operator: Operator,
        arguments: &[Term],
    ) -> SourceResult<Term> {
        self.poll()?;
        let term = self
            .source
            .steps
            .get(self.step)
            .filter(|step| step.source == *span)
            .map(|step| step.term)
            .ok_or(SourceError::InvalidWitness)?;
        require_node_inner(self.snapshot, term, operator, arguments, self.control)?;
        self.consume(span, term)
    }

    fn eval(&mut self, form: &SExpr, _depth: usize) -> SourceResult<Term> {
        let mut frames = vec![SourceFrame::Visit(form)];
        let mut returned = None;
        while let Some(frame) = frames.pop() {
            self.poll()?;
            if frames.len() > self.source.steps.len() {
                return Err(SourceError::InvalidWitness.into());
            }
            match frame {
                SourceFrame::Visit(form) => match &form.kind {
                    SExprKind::Atom(token) => {
                        if !matches!(
                            token.kind,
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                        ) {
                            return Err(SourceError::InvalidSource.into());
                        }
                        returned = Some(
                            if (token.text == "true" || token.text == "false")
                                && self
                                    .environment
                                    .get(&token.text)
                                    .and_then(|stack| stack.last())
                                    .is_none()
                            {
                                self.construct(
                                    &form.span,
                                    Operator::BoolConst(token.text == "true"),
                                    &[],
                                )?
                            } else {
                                if core_arity(&token.text).is_some()
                                    && self
                                        .environment
                                        .get(&token.text)
                                        .and_then(|stack| stack.last())
                                        .is_none()
                                {
                                    return Err(SourceError::InvalidSource.into());
                                }
                                if let Some(&(binding, value)) = self
                                    .environment
                                    .get(&token.text)
                                    .and_then(|stack| stack.last())
                                {
                                    let index = find_controlled(
                                        self.source.substitutions.iter().enumerate(),
                                        self.control,
                                        |(index, substitution)| {
                                            !self.used_substitutions[*index]
                                                && substitution.source == form.span
                                                && substitution.binding == binding
                                                && substitution.term == value
                                        },
                                    )?
                                    .map(|(index, _)| index)
                                    .ok_or(SourceError::InvalidWitness)?;
                                    self.used_substitutions[index] = true;
                                    self.consume(&form.span, value)?
                                } else {
                                    self.function(token, &form.span, &[], &[], None)?
                                }
                            },
                        );
                    }
                    SExprKind::List(items) => {
                        let Some(SExprKind::Atom(head)) = items.first().map(|item| &item.kind)
                        else {
                            return Err(SourceError::InvalidSource.into());
                        };
                        if head.kind == TokenKind::Reserved && head.text == "let" {
                            if items.len() != 3 {
                                return Err(SourceError::InvalidSource.into());
                            }
                            let SExprKind::List(pairs) = &items[1].kind else {
                                return Err(SourceError::InvalidSource.into());
                            };
                            if pairs.is_empty() {
                                return Err(SourceError::InvalidSource.into());
                            }
                            frames.push(SourceFrame::Let {
                                form,
                                pairs,
                                body: &items[2],
                                next: 0,
                                seen: HashSet::new(),
                                additions: Vec::new(),
                                phase: LetPhase::Pair,
                            });
                        } else {
                            if !matches!(
                                head.kind,
                                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                            ) || items.len() < 2
                                || self.environment.contains_key(&head.text)
                            {
                                return Err(SourceError::InvalidSource.into());
                            }
                            frames.push(SourceFrame::Call {
                                form,
                                head,
                                items,
                                next: 1,
                                arguments: Vec::with_capacity(items.len() - 1),
                                sources: Vec::with_capacity(items.len() - 1),
                            });
                            frames.push(SourceFrame::Visit(&items[1]));
                        }
                    }
                },
                SourceFrame::Call {
                    form,
                    head,
                    items,
                    next,
                    mut arguments,
                    mut sources,
                } => {
                    arguments.push(returned.take().ok_or(SourceError::InvalidWitness)?);
                    sources.push(items[next].span.clone());
                    let next = next + 1;
                    if next < items.len() {
                        frames.push(SourceFrame::Call {
                            form,
                            head,
                            items,
                            next,
                            arguments,
                            sources,
                        });
                        frames.push(SourceFrame::Visit(&items[next]));
                    } else {
                        returned = Some(self.function(
                            head,
                            &form.span,
                            &arguments,
                            &sources,
                            Some(items.len() - 1),
                        )?);
                    }
                }
                SourceFrame::Let {
                    form,
                    pairs,
                    body,
                    mut next,
                    mut seen,
                    mut additions,
                    phase,
                } => match phase {
                    LetPhase::Pair => {
                        if next == pairs.len() {
                            for (name, binding, value) in &additions {
                                self.poll()?;
                                self.environment
                                    .entry(name.clone())
                                    .or_default()
                                    .push((*binding, *value));
                            }
                            frames.push(SourceFrame::Let {
                                form,
                                pairs,
                                body,
                                next,
                                seen,
                                additions,
                                phase: LetPhase::Body,
                            });
                            frames.push(SourceFrame::Visit(body));
                        } else {
                            let SExprKind::List(entries) = &pairs[next].kind else {
                                return Err(SourceError::InvalidSource.into());
                            };
                            if entries.len() != 2 {
                                return Err(SourceError::InvalidSource.into());
                            }
                            let name = symbol(&entries[0]).ok_or(SourceError::InvalidSource)?;
                            if !seen.insert(name.text.clone()) {
                                return Err(SourceError::InvalidSource.into());
                            }
                            frames.push(SourceFrame::Let {
                                form,
                                pairs,
                                body,
                                next,
                                seen,
                                additions,
                                phase: LetPhase::Value,
                            });
                            frames.push(SourceFrame::Visit(&entries[1]));
                        }
                    }
                    LetPhase::Value => {
                        let SExprKind::List(entries) = &pairs[next].kind else {
                            return Err(SourceError::InvalidSource.into());
                        };
                        let name = symbol(&entries[0]).ok_or(SourceError::InvalidSource)?;
                        let value = returned.take().ok_or(SourceError::InvalidWitness)?;
                        let index = find_controlled(
                            self.source.bindings.iter().enumerate(),
                            self.control,
                            |(index, binding)| {
                                !self.used_bindings[*index]
                                    && binding.id == BindingId(*index)
                                    && binding.name == name.text
                                    && binding.name_source == entries[0].span
                                    && binding.value_source == entries[1].span
                                    && binding.scope_source == form.span
                                    && binding.value == value
                            },
                        )?
                        .map(|(index, _)| index)
                        .ok_or(SourceError::InvalidWitness)?;
                        self.used_bindings[index] = true;
                        additions.push((name.text.clone(), BindingId(index), value));
                        next += 1;
                        frames.push(SourceFrame::Let {
                            form,
                            pairs,
                            body,
                            next,
                            seen,
                            additions,
                            phase: LetPhase::Pair,
                        });
                    }
                    LetPhase::Body => {
                        let result = returned.take().ok_or(SourceError::InvalidWitness)?;
                        for (name, _, _) in additions.iter().rev() {
                            self.poll()?;
                            let stack = self
                                .environment
                                .get_mut(name)
                                .ok_or(SourceError::InvalidWitness)?;
                            stack.pop();
                            if stack.is_empty() {
                                self.environment.remove(name);
                            }
                        }
                        returned = Some(self.consume(&form.span, result)?);
                    }
                },
            }
        }
        returned.ok_or(SourceError::InvalidWitness.into())
    }

    fn function(
        &mut self,
        head: &Token,
        span: &SourceSpan,
        arguments: &[Term],
        argument_sources: &[SourceSpan],
        list_arity: Option<usize>,
    ) -> SourceResult<Term> {
        self.poll()?;
        if let Some(arity) = list_arity {
            if !arity_valid(core_arity(&head.text).unwrap_or(Arity::AtLeast(1)), arity) {
                return Err(SourceError::InvalidSource.into());
            }
        }
        if let Some(operator) = core_operator(&head.text) {
            return self.core(span, operator, arguments);
        }
        if let Some((index, declaration)) = find_controlled(
            self.source.declarations.iter().enumerate(),
            self.control,
            |(index, resolved)| !self.used_declarations[*index] && resolved.source == head.span,
        )?
        .map(|(index, resolved)| (index, resolved.declaration))
        {
            let view = self
                .snapshot
                .declaration(declaration)
                .ok_or(SourceError::InvalidWitness)?;
            if view.name != head.text
                || find_controlled(
                    self.snapshot.live_declarations(),
                    self.control,
                    |(live, _)| *live == declaration,
                )?
                .is_none()
            {
                return Err(SourceError::InvalidWitness.into());
            }
            let term = self.construct(span, Operator::Apply(declaration), arguments)?;
            self.used_declarations[index] = true;
            return Ok(term);
        }
        let index = find_controlled(
            self.source.expansions.iter().enumerate(),
            self.control,
            |(index, expansion)| {
                !self.used_expansions[*index]
                    && expansion.id == self.next_expansion
                    && expansion.parent.is_none()
                    && expansion.call_source == *span
            },
        )?
        .map(|(index, _)| index)
        .ok_or(SourceError::InvalidSource)?;
        if self.source.expansions[index].definition.name != head.text {
            return Err(SourceError::InvalidSource.into());
        }
        if find_controlled(
            self.snapshot.live_definitions(),
            self.control,
            |definition| definition.id == self.source.expansions[index].definition.id,
        )?
        .is_none()
        {
            return Err(SourceError::InvalidSource.into());
        }
        self.expand(index, arguments, argument_sources)
    }

    fn core(
        &mut self,
        span: &SourceSpan,
        operator: Operator,
        arguments: &[Term],
    ) -> SourceResult<Term> {
        self.poll()?;
        let mut sorts = Vec::with_capacity(arguments.len());
        for &term in arguments {
            self.poll()?;
            sorts.push(
                self.snapshot
                    .term(term)
                    .ok_or(SourceError::InvalidWitness)?
                    .sort,
            );
        }
        infer_sort_inner(self.snapshot, operator, &sorts, self.control)?;
        match operator {
            Operator::And | Operator::Or | Operator::Xor => {
                let mut result = arguments[0];
                for &next in &arguments[1..] {
                    self.poll()?;
                    result = self.construct(span, operator, &[result, next])?;
                }
                Ok(result)
            }
            Operator::Implies => {
                let mut result = *arguments.last().ok_or(SourceError::InvalidSource)?;
                for &prior in arguments[..arguments.len() - 1].iter().rev() {
                    self.poll()?;
                    result = self.construct(span, operator, &[prior, result])?;
                }
                Ok(result)
            }
            Operator::Equal => {
                let mut pairs = Vec::with_capacity(arguments.len() - 1);
                for pair in arguments.windows(2) {
                    self.poll()?;
                    pairs.push(self.construct(span, Operator::Equal, pair)?);
                }
                let mut result = pairs[0];
                for &next in &pairs[1..] {
                    self.poll()?;
                    result = self.construct(span, Operator::And, &[result, next])?;
                }
                Ok(result)
            }
            _ => self.construct(span, operator, arguments),
        }
    }

    fn symbol_is_nullary_boolean(&self, name: &str, span: &SourceSpan) -> SourceResult<bool> {
        self.poll()?;
        let declaration =
            find_controlled(self.source.declarations.iter(), self.control, |resolved| {
                resolved.source == *span
                    && self
                        .snapshot
                        .declaration(resolved.declaration)
                        .is_some_and(|view| {
                            view.name == name
                                && view.arguments.is_empty()
                                && view.result == self.snapshot.bool_sort()
                        })
            })?
            .is_some();
        let definition =
            find_controlled(self.source.expansions.iter(), self.control, |expansion| {
                expansion.call_source == *span
                    && expansion.parent.is_none()
                    && expansion.definition.name == name
                    && expansion.definition.parameters.is_empty()
                    && expansion.definition.result == self.snapshot.bool_sort()
            })?
            .is_some();
        Ok(declaration || definition)
    }

    fn verify_definition(&mut self, definition: &Definition) -> SourceResult<()> {
        let mut frames = vec![DefinitionFrame::Enter(definition)];
        while let Some(frame) = frames.pop() {
            self.poll()?;
            if frames.len()
                > usize::try_from(definition.id.index)
                    .unwrap_or(usize::MAX)
                    .saturating_add(1)
            {
                return Err(SourceError::InvalidDefinition.into());
            }
            match frame {
                DefinitionFrame::Enter(definition) => {
                    if self.checked_definitions.contains(&definition.id) {
                        continue;
                    }
                    if definition.id.session != self.snapshot.owner()
                        || !self.active_definitions.insert(definition.id)
                        || self
                            .snapshot
                            .source_definition(definition.id)
                            .is_none_or(|stored| !std::ptr::eq(stored, definition))
                    {
                        return Err(SourceError::InvalidDefinition.into());
                    }
                    let mut verifier =
                        TemplateCheck::new_with_control(self.snapshot, definition, self.control)?;
                    verifier.check()?;
                    frames.push(DefinitionFrame::Walk(definition, 0));
                }
                DefinitionFrame::Walk(definition, next) => {
                    if let Some(node) = definition.template.nodes.get(next) {
                        frames.push(DefinitionFrame::Walk(definition, next + 1));
                        if let TemplateOperator::Definition(id) = node.operator {
                            let nested = self
                                .snapshot
                                .source_definition(id)
                                .ok_or(SourceError::InvalidDefinition)?;
                            if id.session != definition.id.session
                                || id.index >= definition.id.index
                            {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            frames.push(DefinitionFrame::Enter(nested));
                        }
                    } else {
                        self.active_definitions.remove(&definition.id);
                        self.checked_definitions.insert(definition.id);
                    }
                }
            }
        }
        Ok(())
    }

    fn expand(
        &mut self,
        index: usize,
        arguments: &[Term],
        argument_sources: &[SourceSpan],
    ) -> SourceResult<Term> {
        let mut frames = vec![self.begin_expansion(index, arguments, argument_sources)?];
        let mut returned = None;
        while let Some(mut frame) = frames.pop() {
            self.poll()?;
            if frames.len() > self.source.expansions.len() {
                return Err(SourceError::InvalidWitness.into());
            }
            let template = &frame.expansion.definition.template;
            if frame.pending {
                let term = returned.take().ok_or(SourceError::InvalidWitness)?;
                self.finish_expansion_node(&mut frame, term)?;
                frame.pending = false;
                frame.next_node += 1;
                frames.push(frame);
                continue;
            }
            let Some(node) = template.nodes.get(frame.next_node) else {
                let result = *frame
                    .terms
                    .get(template.root)
                    .ok_or(SourceError::InvalidWitness)?;
                if result != frame.expansion.result
                    || frame.substitution != frame.expansion.substitutions.len()
                {
                    return Err(SourceError::InvalidWitness.into());
                }
                self.consume(&frame.expansion.call_source, result)?;
                if frame.index != self.completed_expansions {
                    return Err(SourceError::InvalidWitness.into());
                }
                self.completed_expansions += 1;
                self.used_expansions[frame.index] = true;
                returned = Some(result);
                continue;
            };
            let mut inputs = Vec::with_capacity(node.arguments.len());
            for &index in &node.arguments {
                self.poll()?;
                inputs.push(*frame.terms.get(index).ok_or(SourceError::InvalidWitness)?);
            }
            if let TemplateOperator::Definition(id) = node.operator {
                let nested = find_controlled(
                    self.source.expansions.iter().enumerate(),
                    self.control,
                    |(index, record)| {
                        !self.used_expansions[*index]
                            && record.id == self.next_expansion
                            && record.parent == Some(frame.expansion.id)
                            && record.call_source == node.source
                            && record.definition.id == id
                    },
                )?
                .map(|(index, _)| index)
                .ok_or(SourceError::InvalidWitness)?;
                let mut sources = Vec::with_capacity(node.arguments.len());
                for &argument in &node.arguments {
                    self.poll()?;
                    sources.push(template.nodes[argument].source.clone());
                }
                frame.pending = true;
                frames.push(frame);
                frames.push(self.begin_expansion(nested, &inputs, &sources)?);
                continue;
            }
            let term = match node.operator {
                TemplateOperator::Parameter(parameter) => {
                    let &term = frame
                        .expansion
                        .arguments
                        .get(parameter)
                        .ok_or(SourceError::InvalidWitness)?;
                    let record = frame
                        .expansion
                        .substitutions
                        .get(frame.substitution)
                        .ok_or(SourceError::InvalidWitness)?;
                    if record.parameter != parameter
                        || record.formal_source
                            != frame.expansion.definition.parameters[parameter].source
                        || record.use_source != node.source
                        || record.actual_source != frame.expansion.argument_sources[parameter]
                        || record.term != term
                    {
                        return Err(SourceError::InvalidWitness.into());
                    }
                    frame.substitution += 1;
                    term
                }
                TemplateOperator::Binding(_) | TemplateOperator::Alias => {
                    *inputs.first().ok_or(SourceError::InvalidWitness)?
                }
                TemplateOperator::Core(operator) => self.core(&node.source, operator, &inputs)?,
                TemplateOperator::Declaration(declaration) => {
                    let declaration_index = find_controlled(
                        self.source.declarations.iter().enumerate(),
                        self.control,
                        |(index, record)| {
                            !self.used_declarations[*index]
                                && record.source == node.source
                                && record.declaration == declaration
                        },
                    )?
                    .map(|(index, _)| index)
                    .ok_or(SourceError::InvalidWitness)?;
                    let term =
                        self.construct(&node.source, Operator::Apply(declaration), &inputs)?;
                    self.used_declarations[declaration_index] = true;
                    term
                }
                TemplateOperator::Definition(_) => unreachable!(),
                TemplateOperator::Quantified(_) | TemplateOperator::Shift(_) => {
                    return Err(SourceError::InvalidWitness.into())
                }
            };
            self.finish_expansion_node(&mut frame, term)?;
            frame.next_node += 1;
            frames.push(frame);
        }
        returned.ok_or(SourceError::InvalidWitness.into())
    }

    fn begin_expansion(
        &mut self,
        index: usize,
        arguments: &[Term],
        argument_sources: &[SourceSpan],
    ) -> SourceResult<ExpansionFrame> {
        self.poll()?;
        let expansion = self
            .source
            .expansions
            .get(index)
            .ok_or(SourceError::InvalidWitness)?;
        let invalid = self.used_expansions[index]
            || expansion.id != self.next_expansion
            || expansion.arguments != arguments
            || expansion.argument_sources != argument_sources
            || expansion.definition.parameters.len() != arguments.len()
            || expansion.definition.template.nodes.len() != expansion.node_terms.len();
        self.poll()?;
        if invalid {
            return Err(SourceError::InvalidWitness.into());
        }
        let expansion = expansion.clone();
        self.poll()?;
        self.next_expansion += 1;
        self.verify_definition(&expansion.definition)?;
        for (parameter, &argument) in expansion.definition.parameters.iter().zip(arguments) {
            self.poll()?;
            if self.snapshot.term(argument).map(|node| node.sort) != Some(parameter.sort) {
                return Err(SourceError::InvalidWitness.into());
            }
        }
        Ok(ExpansionFrame {
            index,
            terms: Vec::with_capacity(expansion.node_terms.len()),
            expansion,
            substitution: 0,
            next_node: 0,
            pending: false,
        })
    }

    fn finish_expansion_node(
        &mut self,
        frame: &mut ExpansionFrame,
        term: Term,
    ) -> SourceResult<()> {
        let node = frame
            .expansion
            .definition
            .template
            .nodes
            .get(frame.next_node)
            .ok_or(SourceError::InvalidWitness)?;
        if self.snapshot.term(term).map(|view| view.sort) != Some(node.sort)
            || frame.expansion.node_terms[frame.next_node] != term
        {
            return Err(SourceError::InvalidWitness.into());
        }
        self.consume(&node.source, term)?;
        frame.terms.push(term);
        Ok(())
    }
}

fn core_operator(name: &str) -> Option<Operator> {
    match name {
        "not" => Some(Operator::Not),
        "and" => Some(Operator::And),
        "or" => Some(Operator::Or),
        "xor" => Some(Operator::Xor),
        "=>" => Some(Operator::Implies),
        "=" => Some(Operator::Equal),
        "distinct" => Some(Operator::Distinct),
        "ite" => Some(Operator::Ite),
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum TemplateValue {
    Parameter(usize, Sort),
    Binding(usize, usize, Sort),
}

struct TemplateCheck<'a> {
    snapshot: &'a QuerySnapshot,
    definition: &'a Definition,
    control: Option<&'a CheckControl>,
    next_node: usize,
    next_binding: usize,
    environment: HashMap<String, Vec<TemplateValue>>,
}

enum TemplateFrame<'a> {
    Visit(&'a SExpr),
    Call {
        form: &'a SExpr,
        head: &'a Token,
        items: &'a [SExpr],
        next: usize,
        arguments: Vec<usize>,
    },
    Let {
        form: &'a SExpr,
        pairs: &'a [SExpr],
        body: &'a SExpr,
        next: usize,
        seen: HashSet<String>,
        additions: Vec<(String, TemplateValue)>,
        phase: LetPhase,
    },
}

impl<'a> TemplateCheck<'a> {
    #[cfg(test)]
    fn new(snapshot: &'a QuerySnapshot, definition: &'a Definition) -> SourceResult<Self> {
        Self::new_with_control(snapshot, definition, None)
    }

    fn new_with_control(
        snapshot: &'a QuerySnapshot,
        definition: &'a Definition,
        control: Option<&'a CheckControl>,
    ) -> SourceResult<Self> {
        let mut environment: HashMap<String, Vec<TemplateValue>> = HashMap::new();
        for (index, parameter) in definition.parameters.iter().enumerate() {
            poll(control)?;
            if environment.contains_key(&parameter.name) {
                return Err(SourceError::InvalidDefinition.into());
            }
            environment.insert(
                parameter.name.clone(),
                vec![TemplateValue::Parameter(index, parameter.sort)],
            );
        }
        Ok(Self {
            snapshot,
            definition,
            control,
            next_node: 0,
            next_binding: 0,
            environment,
        })
    }

    fn poll(&self) -> SourceResult<()> {
        poll(self.control)
    }

    fn check(&mut self) -> SourceResult<()> {
        self.poll()?;
        let SExprKind::List(items) = &self.definition.original.kind else {
            return Err(SourceError::InvalidDefinition.into());
        };
        if items.len() != 5
            || !matches!(&items[0].kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "define-fun")
            || symbol(&items[1]).map(|token| token.text.as_str())
                != Some(self.definition.name.as_str())
            || items[1].span != self.definition.name_source
            || self.definition.name.starts_with('.')
            || core_arity(&self.definition.name).is_some()
            || !sort_matches(
                self.snapshot,
                self.definition.result,
                &items[3],
                self.control,
            )?
        {
            return Err(SourceError::InvalidDefinition.into());
        }
        let SExprKind::List(parameters) = &items[2].kind else {
            return Err(SourceError::InvalidDefinition.into());
        };
        if parameters.len() != self.definition.parameters.len() {
            return Err(SourceError::InvalidDefinition.into());
        }
        for (form, parameter) in parameters.iter().zip(&self.definition.parameters) {
            self.poll()?;
            let SExprKind::List(pair) = &form.kind else {
                return Err(SourceError::InvalidDefinition.into());
            };
            if pair.len() != 2
                || symbol(&pair[0]).map(|token| token.text.as_str())
                    != Some(parameter.name.as_str())
                || pair[0].span != parameter.source
                || !sort_matches(self.snapshot, parameter.sort, &pair[1], self.control)?
            {
                return Err(SourceError::InvalidDefinition.into());
            }
        }
        let root = self.lower(&items[4], 0)?;
        if root != self.definition.template.root
            || self.definition.template.nodes[root].sort != self.definition.result
            || self.next_node != self.definition.template.nodes.len()
            || self.next_binding != self.definition.template.bindings.len()
        {
            return Err(SourceError::InvalidDefinition.into());
        }
        Ok(())
    }

    fn emit(
        &mut self,
        source: &SourceSpan,
        sort: Sort,
        operator: TemplateOperator,
        arguments: &[usize],
    ) -> SourceResult<usize> {
        self.poll()?;
        let index = self.next_node;
        let node = self
            .definition
            .template
            .nodes
            .get(index)
            .ok_or(SourceError::InvalidDefinition)?;
        if node.source != *source
            || node.sort != sort
            || node.operator != operator
            || node.arguments != arguments
        {
            return Err(SourceError::InvalidDefinition.into());
        }
        self.next_node += 1;
        Ok(index)
    }

    fn lower(&mut self, form: &SExpr, _depth: usize) -> SourceResult<usize> {
        let mut frames = vec![TemplateFrame::Visit(form)];
        let mut returned = None;
        while let Some(frame) = frames.pop() {
            self.poll()?;
            if frames.len() > self.definition.template.nodes.len() {
                return Err(SourceError::InvalidDefinition.into());
            }
            match frame {
                TemplateFrame::Visit(form) => match &form.kind {
                    SExprKind::Atom(token) => {
                        if !matches!(
                            token.kind,
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                        ) {
                            return Err(SourceError::InvalidDefinition.into());
                        }
                        returned = Some(
                            if (token.text == "true" || token.text == "false")
                                && self
                                    .environment
                                    .get(&token.text)
                                    .and_then(|stack| stack.last())
                                    .is_none()
                            {
                                self.emit(
                                    &form.span,
                                    self.snapshot.bool_sort(),
                                    TemplateOperator::Core(Operator::BoolConst(
                                        token.text == "true",
                                    )),
                                    &[],
                                )?
                            } else {
                                if core_arity(&token.text).is_some()
                                    && self
                                        .environment
                                        .get(&token.text)
                                        .and_then(|stack| stack.last())
                                        .is_none()
                                {
                                    return Err(SourceError::InvalidDefinition.into());
                                }
                                if let Some(value) = self
                                    .environment
                                    .get(&token.text)
                                    .and_then(|stack| stack.last())
                                    .copied()
                                {
                                    match value {
                                        TemplateValue::Parameter(index, sort) => self.emit(
                                            &form.span,
                                            sort,
                                            TemplateOperator::Parameter(index),
                                            &[],
                                        )?,
                                        TemplateValue::Binding(index, value, sort) => self.emit(
                                            &form.span,
                                            sort,
                                            TemplateOperator::Binding(index),
                                            &[value],
                                        )?,
                                    }
                                } else {
                                    self.application(form, token, &[])?
                                }
                            },
                        );
                    }
                    SExprKind::List(items) => {
                        let Some(SExprKind::Atom(head)) = items.first().map(|item| &item.kind)
                        else {
                            return Err(SourceError::InvalidDefinition.into());
                        };
                        if head.kind == TokenKind::Reserved && head.text == "let" {
                            if items.len() != 3 {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            let SExprKind::List(pairs) = &items[1].kind else {
                                return Err(SourceError::InvalidDefinition.into());
                            };
                            if pairs.is_empty() {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            frames.push(TemplateFrame::Let {
                                form,
                                pairs,
                                body: &items[2],
                                next: 0,
                                seen: HashSet::new(),
                                additions: Vec::new(),
                                phase: LetPhase::Pair,
                            });
                        } else {
                            if !matches!(
                                head.kind,
                                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                            ) || items.len() < 2
                                || self.environment.contains_key(&head.text)
                            {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            frames.push(TemplateFrame::Call {
                                form,
                                head,
                                items,
                                next: 1,
                                arguments: Vec::with_capacity(items.len() - 1),
                            });
                            frames.push(TemplateFrame::Visit(&items[1]));
                        }
                    }
                },
                TemplateFrame::Call {
                    form,
                    head,
                    items,
                    next,
                    mut arguments,
                } => {
                    arguments.push(returned.take().ok_or(SourceError::InvalidDefinition)?);
                    let next = next + 1;
                    if next < items.len() {
                        frames.push(TemplateFrame::Call {
                            form,
                            head,
                            items,
                            next,
                            arguments,
                        });
                        frames.push(TemplateFrame::Visit(&items[next]));
                    } else {
                        returned = Some(self.application(form, head, &arguments)?);
                    }
                }
                TemplateFrame::Let {
                    form,
                    pairs,
                    body,
                    mut next,
                    mut seen,
                    mut additions,
                    phase,
                } => match phase {
                    LetPhase::Pair => {
                        if next == pairs.len() {
                            for (name, value) in &additions {
                                self.poll()?;
                                self.environment
                                    .entry(name.clone())
                                    .or_default()
                                    .push(*value);
                            }
                            frames.push(TemplateFrame::Let {
                                form,
                                pairs,
                                body,
                                next,
                                seen,
                                additions,
                                phase: LetPhase::Body,
                            });
                            frames.push(TemplateFrame::Visit(body));
                        } else {
                            let SExprKind::List(entries) = &pairs[next].kind else {
                                return Err(SourceError::InvalidDefinition.into());
                            };
                            if entries.len() != 2 {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            let name = symbol(&entries[0]).ok_or(SourceError::InvalidDefinition)?;
                            if !seen.insert(name.text.clone()) {
                                return Err(SourceError::InvalidDefinition.into());
                            }
                            frames.push(TemplateFrame::Let {
                                form,
                                pairs,
                                body,
                                next,
                                seen,
                                additions,
                                phase: LetPhase::Value,
                            });
                            frames.push(TemplateFrame::Visit(&entries[1]));
                        }
                    }
                    LetPhase::Value => {
                        let SExprKind::List(entries) = &pairs[next].kind else {
                            return Err(SourceError::InvalidDefinition.into());
                        };
                        let name = symbol(&entries[0]).ok_or(SourceError::InvalidDefinition)?;
                        let value = returned.take().ok_or(SourceError::InvalidDefinition)?;
                        let sort = self
                            .definition
                            .template
                            .nodes
                            .get(value)
                            .ok_or(SourceError::InvalidDefinition)?
                            .sort;
                        let index = self.next_binding;
                        let binding = self
                            .definition
                            .template
                            .bindings
                            .get(index)
                            .ok_or(SourceError::InvalidDefinition)?;
                        if binding.name != name.text
                            || binding.name_source != entries[0].span
                            || binding.value_source != entries[1].span
                            || binding.scope_source != form.span
                            || binding.value != value
                        {
                            return Err(SourceError::InvalidDefinition.into());
                        }
                        self.next_binding += 1;
                        additions.push((
                            name.text.clone(),
                            TemplateValue::Binding(index, value, sort),
                        ));
                        next += 1;
                        frames.push(TemplateFrame::Let {
                            form,
                            pairs,
                            body,
                            next,
                            seen,
                            additions,
                            phase: LetPhase::Pair,
                        });
                    }
                    LetPhase::Body => {
                        let body = returned.take().ok_or(SourceError::InvalidDefinition)?;
                        for (name, _) in additions.iter().rev() {
                            self.poll()?;
                            let stack = self
                                .environment
                                .get_mut(name)
                                .ok_or(SourceError::InvalidDefinition)?;
                            stack.pop();
                            if stack.is_empty() {
                                self.environment.remove(name);
                            }
                        }
                        let sort = self
                            .definition
                            .template
                            .nodes
                            .get(body)
                            .ok_or(SourceError::InvalidDefinition)?
                            .sort;
                        returned =
                            Some(self.emit(&form.span, sort, TemplateOperator::Alias, &[body])?);
                    }
                },
            }
        }
        returned.ok_or(SourceError::InvalidDefinition.into())
    }

    fn application(
        &mut self,
        form: &SExpr,
        head: &Token,
        arguments: &[usize],
    ) -> SourceResult<usize> {
        self.poll()?;
        let mut sorts = Vec::with_capacity(arguments.len());
        for &index in arguments {
            self.poll()?;
            sorts.push(self.definition.template.nodes[index].sort);
        }
        if let Some(operator) = core_operator(&head.text) {
            if !arity_valid(
                core_arity(&head.text).ok_or(SourceError::InvalidDefinition)?,
                arguments.len(),
            ) {
                return Err(SourceError::InvalidDefinition.into());
            }
            let sort = infer_sort_inner(self.snapshot, operator, &sorts, self.control).map_err(
                |failure| match failure {
                    ProducerFailure::Invalid(_) => {
                        ProducerFailure::Invalid(SourceError::InvalidDefinition)
                    }
                    ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                },
            )?;
            return self.emit(
                &form.span,
                sort,
                TemplateOperator::Core(operator),
                arguments,
            );
        }
        let node = self
            .definition
            .template
            .nodes
            .get(self.next_node)
            .ok_or(SourceError::InvalidDefinition)?;
        let (operator, expected, result, name) = match node.operator {
            TemplateOperator::Declaration(id) => {
                let view = self
                    .snapshot
                    .declaration(id)
                    .ok_or(SourceError::InvalidDefinition)?;
                if find_controlled(
                    self.snapshot.live_declarations(),
                    self.control,
                    |(live, _)| *live == id,
                )?
                .is_none()
                {
                    return Err(SourceError::InvalidDefinition.into());
                }
                (
                    node.operator,
                    view.arguments.clone(),
                    view.result,
                    view.name.as_str(),
                )
            }
            TemplateOperator::Definition(id) => {
                let view = self
                    .snapshot
                    .source_definition(id)
                    .ok_or(SourceError::InvalidDefinition)?;
                if find_controlled(self.snapshot.live_definitions(), self.control, |live| {
                    live.id == id
                })?
                .is_none()
                    || id.index >= self.definition.id.index
                {
                    return Err(SourceError::InvalidDefinition.into());
                }
                let mut parameters = Vec::with_capacity(view.parameters.len());
                for parameter in &view.parameters {
                    self.poll()?;
                    parameters.push(parameter.sort);
                }
                (node.operator, parameters, view.result, view.name.as_str())
            }
            _ => return Err(SourceError::InvalidDefinition.into()),
        };
        if head.text != name || !sorts_equal(&expected, &sorts, self.control)? {
            return Err(SourceError::InvalidDefinition.into());
        }
        self.emit(&form.span, result, operator, arguments)
    }
}

fn sort_matches(
    snapshot: &QuerySnapshot,
    sort: Sort,
    form: &SExpr,
    control: Option<&CheckControl>,
) -> SourceResult<bool> {
    poll(control)?;
    let Some(token) = symbol(form) else {
        return Ok(false);
    };
    let live = sort == snapshot.bool_sort()
        || find_controlled(snapshot.live_sorts(), control, |(candidate, _)| {
            *candidate == sort
        })?
        .is_some();
    Ok(live
        && (snapshot
            .sort(sort)
            .is_some_and(|view| view.name.as_deref().unwrap_or("Bool") == token.text)
            || snapshot.sort_alias(&token.text) == Some(sort)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_control::StopReason;
    use crate::definition::define_fun;
    use crate::elaboration::{
        depth_violation, depth_violation_controlled, elaborate, elaborate_assertion, MAX_TERM_DEPTH,
    };
    use crate::query::{CancellationToken, CheckLimits};
    #[cfg(feature = "proofs")]
    use crate::query::{ProofMode, SessionConfig};
    use crate::reader::{ReadOutcome, SExprReader};
    #[cfg(feature = "proofs")]
    use crate::session::CheckStatus;
    use crate::session::{QueryAssumption, Session, SessionError};
    use crate::term::Declaration;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::sync::Arc;
    use std::time::Duration;

    fn form(text: &str) -> SExpr {
        let mut reader = SExprReader::new("original-proof.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected source form: {other:?}"),
        }
    }

    fn declare_bool(session: &mut Session, name: &str) -> Declaration {
        session.declare(name, &[], session.bool_sort()).unwrap()
    }

    fn assert_text(session: &mut Session, text: &str) -> AssertionId {
        let (source, name) = elaborate_assertion(session, form(text)).unwrap();
        session.assert_elaborated(source, name).unwrap()
    }

    #[test]
    fn source_sort_aliases_remain_exact_after_pop_and_name_reuse() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        session.push(1).unwrap();
        session.define_sort("A", sort).unwrap();
        session.define_sort("Flag", session.bool_sort()).unwrap();
        let id = define_fun(&mut session, form("(define-fun f ((x A)) Flag (= x x))")).unwrap();
        let declaration = session.declare("a", &[], sort).unwrap();
        let assertion = assert_text(&mut session, "(f a)");
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        session.pop(1).unwrap();
        session.define_sort("A", session.bool_sort()).unwrap();
        assert_eq!(snapshot.sort_alias("A"), Some(sort));
        assert_eq!(snapshot.sort_alias("Flag"), Some(snapshot.bool_sort()));
        assert!(session.declaration(declaration).is_err());
        drop(session);
        assert_eq!(check_assertion(&snapshot, assertion), Ok(()));
        let definition = snapshot.source_definition(id).unwrap();
        assert_eq!(
            TemplateCheck::new(&snapshot, definition).unwrap().check(),
            Ok(())
        );
        let mut changed = definition.clone();
        let SExprKind::List(items) = &mut changed.original.kind else {
            panic!("definition")
        };
        let SExprKind::List(parameters) = &mut items[2].kind else {
            panic!("parameters")
        };
        let SExprKind::List(pair) = &mut parameters[0].kind else {
            panic!("parameter")
        };
        let SExprKind::Atom(token) = &mut pair[1].kind else {
            panic!("sort")
        };
        token.text = "Flag".to_owned();
        assert!(TemplateCheck::new(&snapshot, &changed)
            .unwrap()
            .check()
            .is_err());
        assert_eq!(
            sort_matches(&snapshot, sort, &form("Unknown"), None),
            Ok(false)
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn authentic_five_thousand_deep_original_unsat_on_small_stack() {
        let (terminal, snapshot, deep, opposite) = std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let mut session = Session::try_with_config(SessionConfig {
                    proof_mode: ProofMode::Enabled,
                    ..SessionConfig::default()
                })
                .unwrap();
                declare_bool(&mut session, "p");
                let depth = 5_000;
                let text = format!(
                    "(let ((x p)) {}x{})",
                    "(let ((x x)) ".repeat(depth - 1),
                    ")".repeat(depth - 1)
                );
                let shallow = elaborate(&mut session, form("p")).unwrap();
                let source = elaborate(&mut session, form(&text)).unwrap();
                assert_eq!(source.term, shallow.term);
                let deep = session.assert_elaborated(source, None).unwrap();
                let opposite = assert_text(&mut session, "(not p)");
                let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                assert!(snapshot
                    .assertion_source(deep)
                    .unwrap()
                    .authentic_for_snapshot(snapshot.owner(), snapshot.generation()));
                let deep_status = session.check(&[], CheckLimits::default());
                let mut shallow_session = Session::try_with_config(SessionConfig {
                    proof_mode: ProofMode::Enabled,
                    ..SessionConfig::default()
                })
                .unwrap();
                declare_bool(&mut shallow_session, "p");
                let shallow_positive = assert_text(&mut shallow_session, "p");
                let shallow_negative = assert_text(&mut shallow_session, "(not p)");
                let shallow_status = shallow_session.check(&[], CheckLimits::default());
                assert_eq!(deep_status, shallow_status);
                assert_eq!(deep_status, Ok(CheckStatus::Unsat));
                assert_eq!(
                    shallow_session
                        .current_terminal()
                        .unwrap()
                        .check_original_unsat()
                        .unwrap()
                        .used_assertions(),
                    &[shallow_positive, shallow_negative]
                );
                assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
                (
                    session.current_terminal().unwrap().clone(),
                    snapshot,
                    deep,
                    opposite,
                )
            })
            .unwrap()
            .join()
            .unwrap();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let theorem = terminal.check_original_unsat().unwrap();
                assert_eq!(theorem.used_assertions(), &[deep, opposite]);
                assert!(theorem.used_assumptions().is_empty());
                assert_eq!(check_assertion(&snapshot, deep), Ok(()));
                let original = snapshot.assertion_source(deep).unwrap();
                assert_eq!(original.bindings.len(), 5_000);
                assert_eq!(original.substitutions.len(), 5_000);
                let mut changed = original.clone();
                let SExprKind::List(items) = &mut changed.original.kind else {
                    unreachable!()
                };
                let SExprKind::Atom(head) = &mut items[0].kind else {
                    unreachable!()
                };
                head.text = String::from("and");
                assert_eq!(
                    SourceCheck::new(&snapshot, &changed).err(),
                    Some(SourceError::InvalidSource.into())
                );

                let mut changed = original.clone();
                changed.steps.pop();
                assert_eq!(
                    SourceCheck::unsealed(&snapshot, &changed).check_assertion(None),
                    Err(ProducerFailure::Invalid(SourceError::InvalidWitness))
                );

                let mut changed = original.clone();
                let middle = changed.substitutions.len() / 2;
                changed.substitutions[middle].binding = BindingId(usize::MAX);
                assert_eq!(
                    SourceCheck::unsealed(&snapshot, &changed).check_assertion(None),
                    Err(ProducerFailure::Invalid(SourceError::InvalidWitness))
                );

                let mut changed = original.clone();
                let middle = changed.bindings.len() / 2;
                changed.bindings[middle].scope_source = changed.original.span.clone();
                assert_eq!(
                    SourceCheck::unsealed(&snapshot, &changed).check_assertion(None),
                    Err(ProducerFailure::Invalid(SourceError::InvalidWitness))
                );

                let cancellation = CancellationToken::new();
                let signal = cancellation.clone();
                let clock = CheckControl::with_test_clock(
                    &CheckLimits {
                        timeout: Some(Duration::from_secs(1)),
                        cancellation: Some(cancellation),
                    },
                    move || {
                        signal.cancel();
                        Duration::ZERO
                    },
                );
                assert_eq!(
                    check_assertion_controlled(&snapshot, deep, &clock),
                    Err(ProducerFailure::Stopped(StopReason::Cancelled))
                );
                assert_eq!(
                    terminal.check_original_unsat().unwrap().used_assertions(),
                    &[deep, opposite]
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn authentic_five_thousand_deep_definition_on_small_stack() {
        let (terminal, snapshot, assertion, opposite, universe) = std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let mut session = Session::try_with_config(SessionConfig {
                    proof_mode: ProofMode::Enabled,
                    ..SessionConfig::default()
                })
                .unwrap();
                declare_bool(&mut session, "p");
                let universe = session.declare_sort("U").unwrap();
                let depth = 5_000;
                let body = format!(
                    "{}x{}",
                    "(let ((y false)) ".repeat(depth),
                    ")".repeat(depth)
                );
                let text = format!("(define-fun f ((x Bool)) Bool {body})");
                let prepared =
                    crate::definition::prepare_definition(&mut session, form(&text)).unwrap();
                session.register_definition(prepared).unwrap();
                let shallow = elaborate(&mut session, form("p")).unwrap();
                let assertion = assert_text(&mut session, "(f p)");
                assert_eq!(session.assertion(assertion).unwrap().term, shallow.term);
                let opposite = assert_text(&mut session, "(not p)");
                let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()),
                    Ok(CheckStatus::Unsat)
                );
                (
                    session.current_terminal().unwrap().clone(),
                    snapshot,
                    assertion,
                    opposite,
                    universe,
                )
            })
            .unwrap()
            .join()
            .unwrap();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                let theorem = terminal.check_original_unsat().unwrap();
                assert_eq!(theorem.used_assertions(), &[assertion, opposite]);
                let source = snapshot.assertion_source(assertion).unwrap();
                let definition = &source.expansions[0].definition;
                assert!(std::ptr::eq(
                    snapshot.source_definition(definition.id).unwrap(),
                    definition.as_ref()
                ));
                assert_eq!(
                    TemplateCheck::new(&snapshot, definition).unwrap().check(),
                    Ok(())
                );

                let mut changed = (**definition).clone();
                let SExprKind::List(items) = &mut changed.original.kind else {
                    unreachable!()
                };
                let SExprKind::List(body) = &mut items[4].kind else {
                    unreachable!()
                };
                let SExprKind::Atom(head) = &mut body[0].kind else {
                    unreachable!()
                };
                head.text = String::from("and");
                assert!(TemplateCheck::new(&snapshot, &changed)
                    .unwrap()
                    .check()
                    .is_err());

                let mut changed = (**definition).clone();
                changed.template.nodes[0].sort = universe;
                assert!(TemplateCheck::new(&snapshot, &changed)
                    .unwrap()
                    .check()
                    .is_err());

                let mut changed = (**definition).clone();
                changed.template.nodes.pop();
                assert!(TemplateCheck::new(&snapshot, &changed)
                    .unwrap()
                    .check()
                    .is_err());

                let mut changed = (**definition).clone();
                let middle = changed.template.bindings.len() / 2;
                changed.template.bindings[middle].scope_source = changed.original.span.clone();
                assert!(TemplateCheck::new(&snapshot, &changed)
                    .unwrap()
                    .check()
                    .is_err());

                let cancellation = CancellationToken::new();
                let signal = cancellation.clone();
                let clock = CheckControl::with_test_clock(
                    &CheckLimits {
                        timeout: Some(Duration::from_secs(1)),
                        cancellation: Some(cancellation),
                    },
                    move || {
                        signal.cancel();
                        Duration::ZERO
                    },
                );
                assert_eq!(
                    TemplateCheck::new_with_control(&snapshot, definition, Some(&clock))
                        .unwrap()
                        .check(),
                    Err(ProducerFailure::Stopped(StopReason::Cancelled))
                );
                assert_eq!(
                    terminal.check_original_unsat().unwrap().used_assertions(),
                    &[assertion, opposite]
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn native_and_textual_roots_survive_scope_retirement_and_disposal() {
        let mut session = Session::new();
        let p = declare_bool(&mut session, "p");
        declare_bool(&mut session, "q");
        declare_bool(&mut session, "r");
        let atom = session.apply(p, &[]).unwrap();
        let native = session.assert(atom, None).unwrap();
        session.push(1).unwrap();
        let textual = assert_text(
            &mut session,
            "(! (let ((x p) (y q)) (let ((x y) (y x)) (and (=> x y r) (= x y r) (or x y r) (xor x y r) (distinct x y) (ite x y r)))) :named outer)",
        );
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let repeated = session.prepare_query(&[], CheckLimits::default()).unwrap();
        session.pop(1).unwrap();
        session.reset_assertions().unwrap();
        drop(session);
        assert_eq!(check_assertion(&snapshot, native), Ok(()));
        assert_eq!(check_assertion(&snapshot, textual), Ok(()));
        assert_eq!(check_assertion(&repeated, textual), Ok(()));
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            check_assertion_controlled(&snapshot, native, &control),
            Ok(())
        );
        assert_eq!(
            check_assertion_controlled(&snapshot, textual, &control),
            Ok(())
        );
        assert_eq!(
            check_assertion_controlled(&repeated, textual, &control),
            Ok(())
        );
        assert!(!snapshot
            .assertion_source(textual)
            .unwrap()
            .authentic_for_snapshot(0, snapshot.generation()));
        assert!(!snapshot
            .assertion_source(textual)
            .unwrap()
            .authentic_for_snapshot(snapshot.owner(), 0));
        let mut foreign = Session::new();
        let foreign_atom = foreign.construct(Operator::BoolConst(true), &[]).unwrap();
        let foreign_id = foreign.assert(foreign_atom, None).unwrap();
        assert_eq!(
            check_assertion(&snapshot, foreign_id),
            Err(SourceError::MissingAssertion)
        );
        assert_eq!(
            check_assumption(&snapshot, 0),
            Err(SourceError::MissingAssumption)
        );
    }

    #[test]
    fn quantified_definitions_cannot_supply_ground_source_witnesses() {
        for (defined, expected) in [
            (true, SourceError::InvalidDefinition),
            (false, SourceError::InvalidSource),
        ] {
            let mut session = Session::try_with_config(crate::query::SessionConfig {
                logic: crate::query::Logic::Uf,
                ..Default::default()
            })
            .unwrap();
            let body = "(let ((u (forall ((b Bool)) b))) false)";
            let id = if defined {
                define_fun(
                    &mut session,
                    form(&format!("(define-fun q () Bool {body})")),
                )
                .unwrap();
                assert_text(&mut session, "q")
            } else {
                assert_text(&mut session, body)
            };
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            assert!(!snapshot.is_quantified());
            assert_eq!(check_assertion(&snapshot, id), Err(expected));
        }
    }

    #[test]
    fn parameterized_nested_definitions_and_defined_assumption_positions() {
        let mut session = Session::new();
        declare_bool(&mut session, "p");
        declare_bool(&mut session, "q");
        define_fun(
            &mut session,
            form("(define-fun f ((x Bool) (y Bool)) Bool (let ((z x) (w y)) (=> z w x)))"),
        )
        .unwrap();
        define_fun(
            &mut session,
            form("(define-fun g ((u Bool)) Bool (and (f u p) (not u)))"),
        )
        .unwrap();
        define_fun(
            &mut session,
            form("(define-fun compound () Bool (and p (not p)))"),
        )
        .unwrap();
        define_fun(&mut session, form("(define-fun constant () Bool true)")).unwrap();
        let assertion = assert_text(&mut session, "(! (g q) :named nested)");
        let assumptions = [
            elaborate(&mut session, form("compound")).unwrap(),
            elaborate(&mut session, form("(not compound)")).unwrap(),
            elaborate(&mut session, form("compound")).unwrap(),
            elaborate(&mut session, form("(not constant)")).unwrap(),
        ];
        let inputs = assumptions
            .iter()
            .map(QueryAssumption::Textual)
            .collect::<Vec<_>>();
        let snapshot = session
            .prepare_query_inputs(&inputs, CheckLimits::default())
            .unwrap();
        drop(session);
        assert_eq!(check_assertion(&snapshot, assertion), Ok(()));
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            check_assertion_controlled(&snapshot, assertion, &control),
            Ok(())
        );
        for ordinal in 0..inputs.len() {
            assert_eq!(check_assumption(&snapshot, ordinal), Ok(()));
            assert_eq!(
                check_assumption_controlled(&snapshot, ordinal, &control),
                Ok(())
            );
        }
        assert_eq!(
            snapshot.assumptions()[0].atom,
            snapshot.assumptions()[2].atom
        );
        assert_eq!(
            snapshot.assumptions()[0].atom,
            snapshot.assumptions()[1].atom
        );
        assert!(!matches!(
            snapshot
                .term(snapshot.assumptions()[0].atom)
                .unwrap()
                .operator,
            Operator::Apply(_)
        ));
    }

    #[test]
    fn non_boolean_ite_definition_and_distinct_replay_after_retirement() {
        let mut session = Session::new();
        let universe = session.declare_sort("U").unwrap();
        session.declare("a", &[], universe).unwrap();
        session.declare("b", &[], universe).unwrap();
        declare_bool(&mut session, "p");
        define_fun(
            &mut session,
            form("(define-fun choose ((x U) (y U)) U (ite p x y))"),
        )
        .unwrap();
        let id = assert_text(&mut session, "(distinct (choose a b) a)");
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        session.reset().unwrap();
        drop(session);
        assert_eq!(check_assertion(&snapshot, id), Ok(()));
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(check_assertion_controlled(&snapshot, id, &control), Ok(()));
    }

    #[test]
    fn ingress_requires_current_generation_while_snapshot_keeps_history() {
        let mut session = Session::new();
        declare_bool(&mut session, "p");
        let stale = elaborate(&mut session, form("p")).unwrap();
        let first = assert_text(&mut session, "p");
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            session.assert_elaborated(stale, None),
            Err(SessionError::InvalidElaboratedTerm)
        );
        drop(session);
        assert_eq!(check_assertion(&snapshot, first), Ok(()));
    }

    #[test]
    fn controlled_source_replay_stops_inside_definition_and_rechecks() {
        let mut session = Session::new();
        declare_bool(&mut session, "p");
        let body = vec!["x"; 128].join(" ");
        define_fun(
            &mut session,
            form(&format!("(define-fun wide ((x Bool)) Bool (and {body}))")),
        )
        .unwrap();
        define_fun(
            &mut session,
            form("(define-fun wide_flag () Bool (wide p))"),
        )
        .unwrap();
        let id = assert_text(&mut session, "(wide p)");
        let source = elaborate(&mut session, form("wide_flag")).unwrap();
        let snapshot = session
            .prepare_query_inputs(&[QueryAssumption::Textual(&source)], CheckLimits::default())
            .unwrap();
        session.reset().unwrap();
        drop(session);

        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        };
        let calls = Rc::new(Cell::new(0));
        let clock_calls = Rc::clone(&calls);
        let baseline = CheckControl::with_test_clock(&limits, move || {
            clock_calls.set(clock_calls.get() + 1);
            Duration::ZERO
        });
        assert_eq!(check_assertion_controlled(&snapshot, id, &baseline), Ok(()));
        let full_calls = calls.get();
        assert!(full_calls > 128);

        let timed_calls = Rc::new(Cell::new(0));
        let clock_calls = Rc::clone(&timed_calls);
        let deadline = full_calls / 2;
        let timed = CheckControl::with_test_clock(&limits, move || {
            let next = clock_calls.get() + 1;
            clock_calls.set(next);
            if next >= deadline {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        assert_eq!(
            check_assertion_controlled(&snapshot, id, &timed),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert!(timed_calls.get() >= deadline);
        assert_eq!(
            check_assertion_controlled(&snapshot, id, &timed),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );

        let cancellation = CancellationToken::new();
        let cancellation_clock = cancellation.clone();
        let cancel_calls = Rc::new(Cell::new(0));
        let clock_calls = Rc::clone(&cancel_calls);
        let cancelling_limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: Some(cancellation),
        };
        let cancelled = CheckControl::with_test_clock(&cancelling_limits, move || {
            let next = clock_calls.get() + 1;
            clock_calls.set(next);
            if next >= full_calls / 2 {
                cancellation_clock.cancel();
            }
            Duration::ZERO
        });
        assert_eq!(
            check_assertion_controlled(&snapshot, id, &cancelled),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        );
        assert!(cancel_calls.get() >= full_calls / 2);

        let fresh = CheckControl::new(&CheckLimits::default());
        assert_eq!(check_assertion_controlled(&snapshot, id, &fresh), Ok(()));
        assert_eq!(check_assumption_controlled(&snapshot, 0, &fresh), Ok(()));
        assert_eq!(check_assertion(&snapshot, id), Ok(()));
        assert_eq!(check_assumption(&snapshot, 0), Ok(()));

        let mut changed = snapshot.assertion_source(id).unwrap().clone();
        changed.steps.pop();
        assert!(matches!(
            SourceCheck::unsealed_with_control(&snapshot, &changed, Some(&fresh))
                .check_assertion(None),
            Err(ProducerFailure::Invalid(_))
        ));

        let mut changed = snapshot.assertion_source(id).unwrap().clone();
        let SExprKind::List(items) = &mut changed.original.kind else {
            unreachable!()
        };
        let SExprKind::Atom(head) = &mut items[0].kind else {
            unreachable!()
        };
        head.text = String::from("other");
        assert_eq!(
            SourceCheck::unsealed_with_control(&snapshot, &changed, Some(&fresh))
                .check_assertion(None),
            Err(ProducerFailure::Invalid(SourceError::InvalidSource))
        );

        let mut changed = snapshot.assertion_source(id).unwrap().clone();
        changed.expansions[0].substitutions[0].term = changed.term;
        assert_eq!(
            SourceCheck::unsealed_with_control(&snapshot, &changed, Some(&fresh))
                .check_assertion(None),
            Err(ProducerFailure::Invalid(SourceError::InvalidWitness))
        );

        let mut definition =
            (*snapshot.assertion_source(id).unwrap().expansions[0].definition).clone();
        let SExprKind::List(items) = &mut definition.original.kind else {
            unreachable!()
        };
        let SExprKind::List(body) = &mut items[4].kind else {
            unreachable!()
        };
        let SExprKind::Atom(head) = &mut body[0].kind else {
            unreachable!()
        };
        head.text = String::from("or");
        assert!(matches!(
            TemplateCheck::new_with_control(&snapshot, &definition, Some(&fresh))
                .unwrap()
                .check(),
            Err(ProducerFailure::Invalid(SourceError::InvalidDefinition))
        ));
    }

    #[test]
    fn controlled_depth_scan_stops_during_wide_original() {
        let original = form(&format!("(and {})", vec!["true"; 256].join(" ")));
        let calls = Rc::new(Cell::new(0));
        let clock_calls = Rc::clone(&calls);
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        };
        let timed = CheckControl::with_test_clock(&limits, move || {
            let next = clock_calls.get() + 1;
            clock_calls.set(next);
            if next >= 40 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        assert_eq!(
            depth_violation_controlled(&original, MAX_TERM_DEPTH, &timed),
            Err(StopReason::TimedOut)
        );
        assert!(calls.get() >= 40);
        assert_eq!(depth_violation(&original, MAX_TERM_DEPTH), None);
    }

    #[test]
    fn independent_replay_rejects_witness_and_original_mutations() {
        let mut session = Session::new();
        declare_bool(&mut session, "p");
        declare_bool(&mut session, "q");
        define_fun(&mut session, form("(define-fun f ((x Bool)) Bool (not x))")).unwrap();
        define_fun(&mut session, form("(define-fun g ((y Bool)) Bool (f y))")).unwrap();
        let id = assert_text(
            &mut session,
            "(! (let ((x p) (y q)) (and (g x) y)) :named a)",
        );
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let source = snapshot.assertion_source(id).unwrap();
        assert_eq!(check_assertion(&snapshot, id), Ok(()));

        let mut changed = source.clone();
        let SExprKind::List(root) = &mut changed.original.kind else {
            unreachable!()
        };
        let SExprKind::Atom(name) = &mut root[3].kind else {
            unreachable!()
        };
        name.text = String::from("other");
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());
        assert!(SourceCheck::new(&snapshot, &changed).is_err());

        let mut changed = source.clone();
        let SExprKind::List(root) = &mut changed.original.kind else {
            unreachable!()
        };
        let SExprKind::List(let_items) = &mut root[1].kind else {
            unreachable!()
        };
        let SExprKind::List(and_items) = &mut let_items[2].kind else {
            unreachable!()
        };
        let SExprKind::Atom(second) = &mut and_items[2].kind else {
            unreachable!()
        };
        second.text = String::from("x");
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.steps.remove(0);
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        let duplicate_span = changed
            .steps
            .iter()
            .position(|step| {
                changed
                    .steps
                    .iter()
                    .filter(|other| other.source == step.source)
                    .count()
                    > 1
            })
            .unwrap();
        changed.steps.remove(duplicate_span);
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.bindings.swap(0, 1);
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.declarations[0].declaration = changed.declarations[1].declaration;
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.expansions.swap(0, 1);
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.expansions[0].substitutions[0].term = snapshot.assertions()[0].term;
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut definition = (*source.expansions[0].definition).clone();
        let SExprKind::List(items) = &mut definition.original.kind else {
            unreachable!()
        };
        let SExprKind::List(body) = &mut items[4].kind else {
            unreachable!()
        };
        let SExprKind::Atom(head) = &mut body[0].kind else {
            unreachable!()
        };
        head.text = String::from("and");
        assert!(TemplateCheck::new(&snapshot, &definition)
            .unwrap()
            .check()
            .is_err());

        let mut definition = (*source.expansions[0].definition).clone();
        let SExprKind::List(items) = &mut definition.original.kind else {
            unreachable!()
        };
        let SExprKind::List(body) = &mut items[4].kind else {
            unreachable!()
        };
        let SExprKind::Atom(argument) = &mut body[1].kind else {
            unreachable!()
        };
        argument.text = String::from("p");
        assert!(TemplateCheck::new(&snapshot, &definition)
            .unwrap()
            .check()
            .is_err());

        let mut changed = source.clone();
        let wrong_id = changed.expansions[1].definition.id;
        std::sync::Arc::make_mut(&mut changed.expansions[0].definition).id = wrong_id;
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.term = source.steps[0].term;
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());

        let mut changed = source.clone();
        changed.original.kind = SExprKind::List(vec![]);
        assert!(SourceCheck::unsealed(&snapshot, &changed)
            .check_assertion(Some("a"))
            .is_err());
    }

    #[test]
    fn controlled_source_record_comparison_agrees_and_stops_mid_record() {
        let mut session = Session::new();
        declare_bool(&mut session, "p");
        define_fun(
            &mut session,
            form("(define-fun f ((x Bool)) Bool (and x p))"),
        )
        .unwrap();
        let id = assert_text(&mut session, "(and (f p) (not (f p)))");
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let source = snapshot.assertion_source(id).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut variants = vec![source.clone()];
        let mut changed = source.clone();
        let SExprKind::List(items) = &mut changed.original.kind else {
            unreachable!()
        };
        let SExprKind::Atom(head) = &mut items[0].kind else {
            unreachable!()
        };
        head.text = String::from("or");
        variants.push(changed);
        let mut changed = source.clone();
        changed.expansions[0].definition = Arc::new((*changed.expansions[0].definition).clone());
        variants.push(changed);
        let mut changed = source.clone();
        Arc::make_mut(&mut changed.expansions[0].definition).name = String::from("altered");
        variants.push(changed);
        for variant in &variants {
            assert_eq!(
                source == variant,
                source.same_record_controlled(variant, &control).unwrap()
            );
            assert_eq!(
                variant.authentic_for_snapshot(snapshot.owner(), snapshot.generation()),
                variant
                    .authentic_for_snapshot_controlled(
                        snapshot.owner(),
                        snapshot.generation(),
                        &control,
                    )
                    .unwrap()
            );
        }
        let complete_calls = Rc::new(Cell::new(0usize));
        let complete = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&complete_calls);
                move || {
                    calls.set(calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        assert_eq!(
            source.authentic_for_snapshot_controlled(
                snapshot.owner(),
                snapshot.generation(),
                &complete,
            ),
            Ok(true)
        );
        assert!(complete_calls.get() > 8);
        let stop_at = complete_calls.get() / 2;
        let stop_calls = Rc::new(Cell::new(0usize));
        let stopped = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&stop_calls);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if next >= stop_at {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            source.authentic_for_snapshot_controlled(
                snapshot.owner(),
                snapshot.generation(),
                &stopped,
            ),
            Err(StopReason::TimedOut)
        );
        assert_eq!(stop_calls.get(), stop_at);
    }

    fn evaluate(snapshot: &QuerySnapshot, term: Term, values: &HashMap<String, bool>) -> bool {
        let node = snapshot.term(term).unwrap();
        let args = node
            .arguments
            .iter()
            .map(|&child| evaluate(snapshot, child, values))
            .collect::<Vec<_>>();
        match node.operator {
            Operator::BitVector(_) => unreachable!("QF_UF fixture"),
            Operator::BoolConst(value) => value,
            Operator::Apply(id) => values[&snapshot.declaration(id).unwrap().name],
            Operator::Not => !args[0],
            Operator::And => args[0] && args[1],
            Operator::Or => args[0] || args[1],
            Operator::Xor => args[0] ^ args[1],
            Operator::Implies => !args[0] || args[1],
            Operator::Equal => args[0] == args[1],
            Operator::Distinct => args
                .iter()
                .enumerate()
                .all(|(i, value)| args[i + 1..].iter().all(|other| value != other)),
            Operator::Ite => {
                if args[0] {
                    args[1]
                } else {
                    args[2]
                }
            }
        }
    }

    #[test]
    fn core_normalization_preserves_boolean_meaning_for_every_valuation() {
        let mut session = Session::new();
        for name in ["p", "q", "r"] {
            declare_bool(&mut session, name);
        }
        let cases = [
            (
                "(and p q r)",
                Box::new(|p: bool, q: bool, r: bool| p && q && r)
                    as Box<dyn Fn(bool, bool, bool) -> bool>,
            ),
            ("(or p q r)", Box::new(|p, q, r| p || q || r)),
            ("(xor p q r)", Box::new(|p, q, r| p ^ q ^ r)),
            ("(=> p q r)", Box::new(|p, q, r| !p || !q || r)),
            ("(= p q r)", Box::new(|p, q, r| p == q && q == r)),
            (
                "(distinct p q r)",
                Box::new(|p, q, r| p != q && p != r && q != r),
            ),
            ("(ite p q r)", Box::new(|p, q, r| if p { q } else { r })),
        ];
        for (text, expected) in cases {
            let id = assert_text(&mut session, text);
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            assert_eq!(check_assertion(&snapshot, id), Ok(()));
            let term = snapshot
                .assertions()
                .iter()
                .find(|assertion| assertion.id == id)
                .unwrap()
                .term;
            for mask in 0..8 {
                let p = mask & 1 != 0;
                let q = mask & 2 != 0;
                let r = mask & 4 != 0;
                let values = HashMap::from([
                    (String::from("p"), p),
                    (String::from("q"), q),
                    (String::from("r"), r),
                ]);
                assert_eq!(
                    evaluate(&snapshot, term, &values),
                    expected(p, q, r),
                    "{text}: {mask}"
                );
            }
        }
    }
}
