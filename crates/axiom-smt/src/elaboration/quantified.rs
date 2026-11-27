//! Quantified forms: `forall` and `exists` binder lists, and the annotations
//! of their bodies.
//!
//! A binder list of `n` variables lowers to `n` nested quantifiers of one
//! variable each, the first variable outermost. A variable is a de Bruijn
//! index counted from the innermost enclosing quantifier, so its term depends
//! on how deep it is used: each variable is a binding whose value is index
//! zero at the depth just inside its quantifier, and a binding used deeper
//! than it was made is shifted by the difference. A `let` value under a
//! quantifier is shifted the same way.
//!
//! An annotation's `:pattern` groups wrap its body in trigger groups, which
//! mean the body and guide the quantifier whose body they are; the other
//! attributes are read and dropped, and `:named` is refused as it is
//! everywhere but the root.

use std::collections::HashMap;
use std::hash::BuildHasherDefault;

use super::{
    session_error, BindingId, ElaborateError, ElaborateErrorKind, Environment, Frame, LocalBinding,
    Lowering, Origin, TagHasher, TaggedName, UnsupportedTerm,
};
use crate::reader::{Node, NodeKind, Syntax, TokenKind};
use crate::session::TermBatch;
use crate::term::{Operator, QuantifiedOperator, Sort};

type Seen<'a> = std::collections::HashSet<TaggedName<'a>, BuildHasherDefault<TagHasher>>;

fn malformed(form: Node<'_>, kind: ElaborateErrorKind) -> ElaborateError {
    ElaborateError {
        span: form.span(),
        kind,
    }
}

/// The quantified state of one lowering pass, made by its first quantifier.
/// The pass holds it boxed and reaches it through [`Lowering`]'s methods
/// here, each out of line, so its frame and its code stay as they are
/// without quantifiers.
#[derive(Default)]
pub(super) struct QuantifiedScope {
    /// The number of quantified variables in scope.
    pub(super) depth: u32,
    /// The sorts of those variables, outermost first.
    sorts: Vec<Sort>,
    /// The node indices of each annotation's body, then its trigger terms.
    operands: Vec<usize>,
    /// The size of each trigger group in `operands`.
    sizes: Vec<usize>,
    /// Each binding value already shifted in this pass, by value and shift.
    shifts: HashMap<(u32, u32), u32>,
}

impl Lowering {
    /// Binds `form`, a use of `binding` deeper in `scope` than it was made, to
    /// the binding's value shifted past the quantifiers between.
    #[inline(never)]
    pub(super) fn bind_shifted(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'_>,
        binding: LocalBinding,
        scope: &mut Option<Box<QuantifiedScope>>,
    ) -> Result<u32, ElaborateError> {
        let scope = scope.get_or_insert_with(Box::default);
        let term = self.shifted(
            batch,
            form,
            binding.term,
            scope.depth - binding.depth,
            &mut scope.shifts,
        )?;
        Ok(self.bind(batch, form, binding.id, term))
    }

    /// Opens the form `form` headed by the reserved word `head` when it is a
    /// quantifier or an annotation: pushes its frame and returns the node
    /// index to lower next. Another head is `None`.
    #[allow(
        clippy::too_many_arguments,
        reason = "The lowering pass's state is borrowed in parts."
    )]
    #[inline(never)]
    pub(super) fn open_quantified<'a>(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'a>,
        head: &str,
        environment: &mut Environment<'a>,
        seen: &mut Seen<'a>,
        scope: &mut Option<Box<QuantifiedScope>>,
        frames: &mut Vec<Frame>,
    ) -> Result<Option<usize>, ElaborateError> {
        match head {
            "forall" | "exists" => {
                let scope = scope.get_or_insert_with(Box::default);
                let (body, count) = self.open_quantifier(
                    batch,
                    form,
                    environment,
                    seen,
                    &mut scope.sorts,
                    &mut scope.depth,
                )?;
                frames.push(Frame::Quantifier {
                    form: form.index(),
                    forall: head == "forall",
                    count,
                });
                Ok(Some(body))
            }
            "!" => {
                let scope = scope.get_or_insert_with(Box::default);
                let start = scope.operands.len();
                let sizes = scope.sizes.len();
                let (body, groups) = read_annotation(form, &mut scope.operands, &mut scope.sizes)?;
                if groups > 0 {
                    frames.push(Frame::Annotated {
                        form: form.index(),
                        start,
                        sizes,
                        next: 1,
                    });
                }
                Ok(Some(body))
            }
            _ => Ok(None),
        }
    }

    /// Takes `term`, just lowered, into the quantifier or annotation frame on
    /// top of `frames`. Returns the node index to lower next, or `None` once
    /// the frame is closed and `term` is its term.
    #[allow(
        clippy::too_many_arguments,
        reason = "The lowering pass's state is borrowed in parts."
    )]
    #[inline(never)]
    pub(super) fn close_quantified(
        &mut self,
        batch: &mut TermBatch<'_>,
        syntax: &Syntax,
        term: &mut u32,
        results: &mut Vec<u32>,
        environment: &mut Environment<'_>,
        scope: &mut Option<Box<QuantifiedScope>>,
        frames: &mut Vec<Frame>,
    ) -> Result<Option<usize>, ElaborateError> {
        let scope = scope.get_or_insert_with(Box::default);
        match frames.last_mut() {
            Some(&mut Frame::Quantifier {
                form,
                forall,
                count,
            }) => {
                frames.pop();
                *term = self.close_quantifier(
                    batch,
                    syntax.node(form),
                    forall,
                    count,
                    *term,
                    &mut scope.sorts,
                )?;
                for _ in 0..count {
                    environment.pop();
                }
                scope.depth -= count as u32;
                Ok(None)
            }
            Some(Frame::Annotated {
                form,
                start,
                sizes,
                next,
            }) => {
                results.push(*term);
                if *start + *next < scope.operands.len() {
                    let index = scope.operands[*start + *next];
                    *next += 1;
                    return Ok(Some(index));
                }
                let (form, start, sizes) = (*form, *start, *sizes);
                frames.pop();
                let first = results.len() - (scope.operands.len() - start);
                *term = self.close_annotation(
                    batch,
                    syntax.node(form),
                    results[first],
                    &results[first + 1..],
                    &scope.sizes[sizes..],
                )?;
                results.truncate(first);
                scope.operands.truncate(start);
                scope.sizes.truncate(sizes);
                Ok(None)
            }
            _ => unreachable!("a quantifier or annotation frame is on top"),
        }
    }

    /// Opens the quantifier `form`: binds its variables, one level deeper each,
    /// and pushes their sorts. Returns its body's node index and its number of
    /// variables.
    fn open_quantifier<'a>(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'a>,
        environment: &mut Environment<'a>,
        seen: &mut Seen<'a>,
        sorts: &mut Vec<Sort>,
        depth: &mut u32,
    ) -> Result<(usize, usize), ElaborateError> {
        let NodeKind::List(items) = form.kind() else {
            unreachable!("a quantifier form is a list")
        };
        if items.len() != 3 {
            return Err(malformed(form, ElaborateErrorKind::MalformedQuantifier));
        }
        let binders_form = items.get(1);
        let NodeKind::List(binders) = binders_form.kind() else {
            return Err(malformed(
                binders_form,
                ElaborateErrorKind::MalformedQuantifier,
            ));
        };
        if binders.is_empty() {
            return Err(malformed(
                binders_form,
                ElaborateErrorKind::MalformedQuantifier,
            ));
        }
        seen.clear();
        let mut resolved = Vec::with_capacity(binders.len());
        for binder in binders.iter() {
            let NodeKind::List(pair) = binder.kind() else {
                return Err(malformed(binder, ElaborateErrorKind::MalformedQuantifier));
            };
            if pair.len() != 2 {
                return Err(malformed(binder, ElaborateErrorKind::MalformedQuantifier));
            }
            let NodeKind::Atom(name) = pair.get(0).kind() else {
                return Err(malformed(binder, ElaborateErrorKind::MalformedQuantifier));
            };
            for token in [name] {
                if !matches!(
                    token.kind(),
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) {
                    return Err(ElaborateError {
                        span: token.span(),
                        kind: ElaborateErrorKind::MalformedQuantifier,
                    });
                }
            }
            let text = name.text();
            let tag = batch.symbol_tag(text);
            if !seen.insert(TaggedName { tag, name: text }) {
                return Err(ElaborateError {
                    span: name.span(),
                    kind: ElaborateErrorKind::DuplicateBinder(text.to_owned()),
                });
            }
            let sort = if batch.bit_vector_logic() {
                super::bv_quantified::sort(batch, pair.get(1))?
            } else {
                let NodeKind::Atom(sort) = pair.get(1).kind() else {
                    return Err(malformed(binder, ElaborateErrorKind::MalformedQuantifier));
                };
                batch
                    .lookup_sort(sort.text())
                    .map_err(|error| ElaborateError {
                        span: sort.span(),
                        kind: ElaborateErrorKind::Session(error),
                    })?
            };
            resolved.push((TaggedName { tag, name: text }, sort, binder));
        }
        for (name, sort, binder) in resolved {
            let variable = self.quantified(
                batch,
                binder,
                QuantifiedOperator::Bound { index: 0, sort },
                &[],
            )?;
            *depth += 1;
            let id = BindingId(self.next_binding);
            self.next_binding += 1;
            environment.push(
                name,
                LocalBinding {
                    id,
                    term: variable,
                    depth: *depth,
                },
            );
            sorts.push(sort);
        }
        Ok((items.get(2).index(), binders.len()))
    }

    /// Closes the quantifier `form` of `count` variables over `body`: the
    /// innermost variable's quantifier first.
    fn close_quantifier(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'_>,
        forall: bool,
        count: usize,
        body: u32,
        sorts: &mut Vec<Sort>,
    ) -> Result<u32, ElaborateError> {
        let mut term = body;
        for _ in 0..count {
            let sort = sorts.pop().expect("an open quantifier's variable");
            let operator = if forall {
                QuantifiedOperator::Forall(sort)
            } else {
                QuantifiedOperator::Exists(sort)
            };
            term = self.quantified(batch, form, operator, &[term])?;
        }
        Ok(term)
    }

    /// Wraps `body` in the trigger groups of `sizes`, in order, whose terms
    /// follow it in `operands`.
    fn close_annotation(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'_>,
        body: u32,
        operands: &[u32],
        sizes: &[usize],
    ) -> Result<u32, ElaborateError> {
        let mut term = body;
        let mut next = 0;
        let mut arguments = Vec::new();
        for &size in sizes {
            arguments.clear();
            arguments.push(term);
            arguments.extend_from_slice(&operands[next..next + size]);
            next += size;
            term = self.quantified(batch, form, QuantifiedOperator::Pattern, &arguments)?;
        }
        Ok(term)
    }

    /// Applies the reserved declaration of `operator` to `arguments`; a
    /// pattern's declaration is the one over its trigger terms' sorts.
    pub(super) fn quantified(
        &mut self,
        batch: &mut TermBatch<'_>,
        origin: impl Origin,
        operator: QuantifiedOperator,
        arguments: &[u32],
    ) -> Result<u32, ElaborateError> {
        let triggers: Vec<Sort> = match operator {
            QuantifiedOperator::Pattern => arguments[1..]
                .iter()
                .map(|&trigger| batch.sort_at(trigger))
                .collect(),
            _ => Vec::new(),
        };
        let declaration = batch
            .quantified_declaration(operator, &triggers)
            .map_err(|error| session_error(origin, error))?;
        self.construct(batch, origin, Operator::Apply(declaration), arguments)
    }

    /// Moves the variables free in `term` past `amount` enclosing quantifiers.
    pub(super) fn shifted(
        &mut self,
        batch: &mut TermBatch<'_>,
        origin: impl Origin,
        term: u32,
        amount: u32,
        shifts: &mut HashMap<(u32, u32), u32>,
    ) -> Result<u32, ElaborateError> {
        if let Some(&term) = shifts.get(&(term, amount)) {
            return Ok(term);
        }
        let mut done: HashMap<(u32, u32), u32> = HashMap::new();
        let mut pending = vec![(term, 0, false)];
        while let Some((term, cutoff, ready)) = pending.pop() {
            if done.contains_key(&(term, cutoff)) {
                continue;
            }
            let (operator, children) = batch.operator_at(term);
            let quantified = match operator {
                Operator::Apply(declaration) => batch.quantified_operator(declaration),
                _ => None,
            };
            if let Some(QuantifiedOperator::Bound { index, sort }) = quantified {
                let shifted = if index >= cutoff {
                    let index = index.checked_add(amount).ok_or_else(|| ElaborateError {
                        span: origin.span(),
                        kind: ElaborateErrorKind::DepthExceeded {
                            limit: u32::MAX as usize,
                        },
                    })?;
                    let operator = QuantifiedOperator::Bound { index, sort };
                    self.quantified(batch, origin, operator, &[])?
                } else {
                    term
                };
                done.insert((term, cutoff), shifted);
                continue;
            }
            let inner = match quantified {
                Some(QuantifiedOperator::Forall(_) | QuantifiedOperator::Exists(_)) => cutoff + 1,
                _ => cutoff,
            };
            if !ready {
                pending.push((term, cutoff, true));
                pending.extend(children.iter().map(|&child| (child, inner, false)));
                continue;
            }
            let arguments: Vec<u32> = children
                .iter()
                .map(|&child| done[&(child, inner)])
                .collect();
            let shifted = if arguments == children {
                term
            } else {
                self.construct(batch, origin, operator, &arguments)?
            };
            done.insert((term, cutoff), shifted);
        }
        let shifted = done[&(term, 0)];
        shifts.insert((term, amount), shifted);
        Ok(shifted)
    }
}

/// Reads the annotation `form`; when it has `:pattern` groups, pushes its
/// body's node index, then the node index of each group's terms and each
/// group's size. Returns the body's node index and the number of groups.
fn read_annotation(
    form: Node<'_>,
    operands: &mut Vec<usize>,
    sizes: &mut Vec<usize>,
) -> Result<(usize, usize), ElaborateError> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!("an annotation form is a list")
    };
    if items.len() < 3 {
        return Err(malformed(form, ElaborateErrorKind::MalformedAnnotation));
    }
    let body = items.get(1).index();
    let mut groups = 0;
    let mut position = 2;
    while position < items.len() {
        let attribute = items.get(position);
        let NodeKind::Atom(keyword) = attribute.kind() else {
            return Err(malformed(
                attribute,
                ElaborateErrorKind::MalformedAnnotation,
            ));
        };
        if keyword.kind() != TokenKind::Keyword {
            return Err(malformed(
                attribute,
                ElaborateErrorKind::MalformedAnnotation,
            ));
        }
        position += 1;
        let value = (position < items.len())
            .then(|| items.get(position))
            .filter(|value| !matches!(value.kind(), NodeKind::Atom(token) if token.kind() == TokenKind::Keyword));
        if value.is_some() {
            position += 1;
        }
        match keyword.text() {
            ":named" => {
                return Err(malformed(
                    attribute,
                    ElaborateErrorKind::Unsupported(UnsupportedTerm::Annotation),
                ))
            }
            ":pattern" => {
                let Some(NodeKind::List(terms)) = value.map(|value| value.kind()) else {
                    return Err(malformed(
                        attribute,
                        ElaborateErrorKind::MalformedAnnotation,
                    ));
                };
                if terms.is_empty() {
                    return Err(malformed(
                        attribute,
                        ElaborateErrorKind::MalformedAnnotation,
                    ));
                }
                if groups == 0 {
                    operands.push(body);
                }
                operands.extend(terms.iter().map(|term| term.index()));
                sizes.push(terms.len());
                groups += 1;
            }
            _ => {}
        }
    }
    Ok((body, groups))
}
