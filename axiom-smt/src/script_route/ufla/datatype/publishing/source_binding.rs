use std::collections::{HashMap, HashSet};

use super::{Form, Original, Ty};
use crate::check_control::CheckControl;
use crate::query::QuerySnapshot;
use crate::reader::{SExprKind, TokenKind};
use crate::term::{BitVectorOperator, Declaration, Operator, Sort, SortDescriptor, Term};

#[derive(Debug, Eq, PartialEq)]
enum Kind {
    Bool,
    Word(u32),
    Named(String),
    Array(u32, u32),
}

struct Matcher<'a> {
    original: &'a Original,
    source: &'a QuerySnapshot,
    sorts: HashMap<Sort, Sort>,
    inverse_sorts: HashMap<Sort, Sort>,
}

fn failure() -> String {
    "the publishing graph differs from the native source".into()
}

impl Matcher<'_> {
    fn source_sort(&self, sort: Sort) -> Result<Kind, String> {
        if let Some(array) = self
            .source
            .captured_arrays()
            .iter()
            .find(|array| array.roles.array == sort)
        {
            return match (&array.index, &array.element) {
                (SortDescriptor::BitVector(index), SortDescriptor::BitVector(element)) => {
                    Ok(Kind::Array(index.get(), element.get()))
                }
                _ => Err(failure()),
            };
        }
        match self.source.sort_descriptor(sort) {
            Some(SortDescriptor::Boolean) => Ok(Kind::Bool),
            Some(SortDescriptor::BitVector(width)) => Ok(Kind::Word(width.get())),
            Some(SortDescriptor::Uninterpreted(name)) => Ok(Kind::Named(name.clone())),
            _ => Err(failure()),
        }
    }

    fn sort(&mut self, source: Sort, original: Sort) -> Result<(), String> {
        let expected = self.source_sort(source)?;
        let actual = match self.original.types.get(&original) {
            Some(Ty::Bool) => Kind::Bool,
            Some(Ty::BitVec(width)) => Kind::Word(*width),
            Some(Ty::Named(name)) => Kind::Named(name.clone()),
            Some(Ty::Array(index, element)) => Kind::Array(*index, *element),
            _ => return Err(failure()),
        };
        if expected != actual
            || self
                .sorts
                .get(&source)
                .is_some_and(|&mapped| mapped != original)
            || self
                .inverse_sorts
                .get(&original)
                .is_some_and(|&mapped| mapped != source)
        {
            return Err(failure());
        }
        self.sorts.insert(source, original);
        self.inverse_sorts.insert(original, source);
        Ok(())
    }

    fn declaration(&mut self, source: Declaration, original: Declaration) -> Result<(), String> {
        let expected = self.source.declaration(source).ok_or_else(failure)?;
        let actual = self
            .original
            .input
            .context
            .declaration(original)
            .map_err(super::error)?;
        if expected.name != actual.name || expected.arguments.len() != actual.arguments.len() {
            return Err(failure());
        }
        self.sort(expected.result, actual.result)?;
        for (&expected, &actual) in expected.arguments.iter().zip(actual.arguments) {
            self.sort(expected, actual)?;
        }
        Ok(())
    }

    fn array_operation(&self, declaration: Declaration) -> Result<Option<&'static str>, String> {
        for array in self.source.captured_arrays() {
            let roles = array.roles;
            let (head, arguments, result) = if declaration == roles.select {
                ("select", vec![roles.array, roles.index], roles.element)
            } else if declaration == roles.store {
                (
                    "store",
                    vec![roles.array, roles.index, roles.element],
                    roles.array,
                )
            } else {
                continue;
            };
            let actual = self.source.declaration(declaration).ok_or_else(failure)?;
            if actual.arguments != arguments || actual.result != result {
                return Err(failure());
            }
            return Ok(Some(head));
        }
        Ok(None)
    }

    fn operation(&self, term: Term, expected: &str) -> Result<(), String> {
        match self.original.forms.get(&term) {
            Some(Form::Numeric(actual)) if actual == expected => Ok(()),
            _ => Err(failure()),
        }
    }
}

fn operator(operator: BitVectorOperator) -> String {
    use BitVectorOperator as P;
    match operator {
        P::Extract(high, low) => format!("(_ extract {high} {low})"),
        P::Repeat(count)
        | P::ZeroExtend(count)
        | P::SignExtend(count)
        | P::RotateLeft(count)
        | P::RotateRight(count) => format!("(_ {} {count})", operator.name()),
        _ => operator.name().into(),
    }
}

fn literal(original: &Original, term: Term, value: &str, width: u32) -> Result<(), String> {
    let Some(Form::Literal(text)) = original.forms.get(&term) else {
        return Err(failure());
    };
    let expressions = super::parse(text)?;
    let [expression] = expressions.as_slice() else {
        return Err(failure());
    };
    let SExprKind::List(parts) = &expression.kind else {
        return Err(failure());
    };
    let [head, number, size] = parts.as_slice() else {
        return Err(failure());
    };
    let (SExprKind::Atom(head), SExprKind::Atom(number), SExprKind::Atom(size)) =
        (&head.kind, &number.kind, &size.kind)
    else {
        return Err(failure());
    };
    let digits = number.text.strip_prefix("bv").ok_or_else(failure)?;
    if head.kind != TokenKind::Reserved
        || head.text != "_"
        || number.kind != TokenKind::SimpleSymbol
        || digits.is_empty()
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
        || size.kind != TokenKind::Numeral
        || size.text.parse::<u32>().ok() != Some(width)
        || rug::Integer::from_str_radix(digits, 10)
            .map_err(|_| failure())?
            .to_string()
            != value
    {
        return Err(failure());
    }
    Ok(())
}

pub(super) fn check(
    original: &Original,
    source: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), String> {
    if !original.input.signature.sorts.is_empty()
        || !original.input.declared.is_empty()
        || !source.assumptions().is_empty()
        || source.assertions().len() != original.input.assertions.len()
    {
        return Err(failure());
    }
    let mut matcher = Matcher {
        original,
        source,
        sorts: HashMap::new(),
        inverse_sorts: HashMap::new(),
    };
    let mut pending: Vec<_> = source
        .assertions()
        .iter()
        .zip(&original.input.assertions)
        .map(|(source, &original)| (source.term, original))
        .collect();
    let mut seen = HashSet::new();
    while let Some((source_term, original_term)) = pending.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if !seen.insert((source_term, original_term)) {
            continue;
        }
        let source_node = source.term(source_term).ok_or_else(failure)?;
        let original_node = original
            .input
            .context
            .term(original_term)
            .map_err(super::error)?;
        let arguments: Vec<_> = original_node.arguments().collect();
        matcher.sort(source_node.sort, original_node.sort)?;
        if source_node.arguments.len() != arguments.len() {
            return Err(failure());
        }
        match source_node.operator {
            Operator::Apply(declaration) => {
                let Operator::Apply(actual) = original_node.operator else {
                    return Err(failure());
                };
                if let Some(head) = matcher.array_operation(declaration)? {
                    matcher.operation(original_term, head)?;
                } else {
                    if original.forms.contains_key(&original_term) {
                        return Err(failure());
                    }
                    matcher.declaration(declaration, actual)?;
                }
            }
            Operator::BitVector(operation) => {
                if !matches!(original_node.operator, Operator::Apply(_)) {
                    return Err(failure());
                }
                let descriptor = source
                    .bit_vector_descriptor(operation)
                    .ok_or_else(failure)?;
                if let Some(operation) = descriptor.operator {
                    matcher.operation(original_term, &operator(operation))?;
                } else {
                    literal(
                        original,
                        original_term,
                        descriptor.literal.as_deref().ok_or_else(failure)?,
                        source
                            .bit_vector_width(source_node.sort)
                            .ok_or_else(failure)?,
                    )?;
                }
            }
            expected if expected != original_node.operator => return Err(failure()),
            _ => {}
        }
        pending.extend(source_node.arguments.iter().copied().zip(arguments));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
