use super::model::*;
use super::prepare::{admitted_operator, classify_head, error, outside_integer_sort, LocalEnv};
use crate::exact::ExactInteger;
use crate::reader::{Node, NodeKind, SExpr, TokenKind};
use std::sync::Arc;

pub(super) fn admitted(text: &str, env: &RealSyntaxEnvironment) -> Option<RealSyntaxOperator> {
    if env.logic.is_integer() {
        match text {
            "/" => return None,
            "div" => return Some(RealSyntaxOperator::IntegerDiv),
            "mod" => return Some(RealSyntaxOperator::Mod),
            "abs" => return Some(RealSyntaxOperator::Abs),
            _ => {}
        }
    }
    admitted_operator(text)
}

pub(super) fn sort(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
) -> Result<RealSyntaxSort, RealSyntaxOutcome> {
    let NodeKind::Atom(token) = form.kind() else {
        return Err(error(
            form,
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(match form.kind() {
                    NodeKind::List(items) if !items.is_empty() => match items.get(0).kind() {
                        NodeKind::Atom(head) if head.text() == "_" && items.len() > 1 => {
                            match items.get(1).kind() {
                                NodeKind::Atom(name) => name.text(),
                                _ => "indexed sort",
                            }
                        }
                        NodeKind::Atom(head) => head.text(),
                        _ => "sort constructor",
                    },
                    _ => "sort constructor",
                }),
            },
        ));
    };
    if !matches!(
        token.kind(),
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) {
        let name = Arc::from(token.text());
        return Err(error(
            form,
            if outside_integer_sort(token.text()) {
                RealSyntaxErrorKind::OutsideLogic { name }
            } else {
                RealSyntaxErrorKind::UnknownSort { name }
            },
        ));
    }
    match token.text() {
        "Int" => Ok(RealSyntaxSort::Integer),
        "Bool" => Ok(RealSyntaxSort::Boolean),
        other => {
            if let Some(&id) = env.sort_by_name.get(other) {
                return Ok(RealSyntaxSort::Uninterpreted(id));
            }
            let name = Arc::from(other);
            Err(error(
                form,
                if outside_integer_sort(other) {
                    RealSyntaxErrorKind::OutsideLogic { name }
                } else {
                    RealSyntaxErrorKind::UnknownSort { name }
                },
            ))
        }
    }
}

fn qualified(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
    local: &LocalEnv,
) -> Result<(RealSyntaxOperator, RealSyntaxSort), RealSyntaxOutcome> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    if items.len() != 3 {
        return Err(error(form, RealSyntaxErrorKind::NonSymbolHead));
    }
    let NodeKind::Atom(token) = items.get(1).kind() else {
        return Err(error(form, RealSyntaxErrorKind::NonSymbolHead));
    };
    if !matches!(
        token.kind(),
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
    ) {
        return Err(error(form, RealSyntaxErrorKind::NonSymbolHead));
    }
    if local.get(token.text()).is_some() {
        return Err(error(form, RealSyntaxErrorKind::NonSymbolHead));
    }
    let operator = classify_head(&token, env)?;
    let expected = match operator {
        RealSyntaxOperator::Symbol(id) => env.symbols[id].result_sort,
        RealSyntaxOperator::DefinedFunction(id) => env.definitions[id].result_sort,
        RealSyntaxOperator::True | RealSyntaxOperator::False => RealSyntaxSort::Boolean,
        _ => return Err(error(form, RealSyntaxErrorKind::NonSymbolHead)),
    };
    let found = sort(items.get(2), env)?;
    if expected != found {
        return Err(error(
            form,
            RealSyntaxErrorKind::SortMismatch { expected, found },
        ));
    }
    Ok((operator, found))
}

fn first_text(form: Node<'_>) -> Option<&str> {
    let NodeKind::List(items) = form.kind() else {
        return None;
    };
    if items.is_empty() {
        return None;
    }
    let NodeKind::Atom(token) = items.get(0).kind() else {
        return None;
    };
    (token.kind() == TokenKind::Reserved).then(|| token.text())
}

pub(super) fn bare_qualified(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
    local: &LocalEnv,
    nodes: &mut Vec<PreparedRealSyntaxNode>,
) -> Result<Option<usize>, RealSyntaxOutcome> {
    if first_text(form) != Some("as") {
        return Ok(None);
    }
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    if items.len() == 3 {
        if let NodeKind::Atom(token) = items.get(1).kind() {
            if let Some(id) = local.get(token.text()).filter(|_| {
                matches!(
                    token.kind(),
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                )
            }) {
                let expected = nodes[id].sort();
                let found = sort(items.get(2), env)?;
                if expected != found {
                    return Err(error(
                        form,
                        RealSyntaxErrorKind::SortMismatch { expected, found },
                    ));
                }
                return Ok(Some(id));
            }
        }
    }
    let (operator, sort) = qualified(form, env, local)?;
    let arity = match operator {
        RealSyntaxOperator::Symbol(id) => env.symbols[id].arg_sorts.len(),
        RealSyntaxOperator::DefinedFunction(id) => env.definitions[id].params.len(),
        _ => 0,
    };
    if arity != 0 {
        return Err(error(
            form,
            RealSyntaxErrorKind::Arity {
                expected_min: arity,
                expected_max: Some(arity),
                actual: 0,
            },
        ));
    }
    let id = nodes.len();
    nodes.push(PreparedRealSyntaxNode::Application {
        operator,
        children: vec![],
        sort,
        constant: None,
    });
    Ok(Some(id))
}

pub(super) fn application(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
    local: &LocalEnv,
    limit: usize,
) -> Result<(RealSyntaxOperator, usize, usize), RealSyntaxOutcome> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    let head = items.get(0);
    let operator = match head.kind() {
        NodeKind::Atom(token) => {
            if !matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) {
                return Err(error(head, RealSyntaxErrorKind::NonSymbolHead));
            }

            if local.get(token.text()).is_some() {
                return Err(error(head, RealSyntaxErrorKind::NonSymbolHead));
            }
            classify_head(&token, env)?
        }
        NodeKind::List(_) if env.logic.is_integer() && first_text(head) == Some("_") => {
            divisibility_index(form)?;
            RealSyntaxOperator::Divisible
        }
        NodeKind::List(_) if env.logic.is_integer() && first_text(head) == Some("as") => {
            qualified(head, env, local)?.0
        }
        _ => return Err(error(head, RealSyntaxErrorKind::NonSymbolHead)),
    };
    if matches!(operator, RealSyntaxOperator::DefinedFunction(id) if id >= limit) {
        return Err(error(head, RealSyntaxErrorKind::UnknownSymbol));
    }
    let count = items.len() - 1;
    if count == 0 {
        return Err(error(
            form,
            RealSyntaxErrorKind::Arity {
                expected_min: 1,
                expected_max: None,
                actual: count,
            },
        ));
    }
    if matches!(
        operator,
        RealSyntaxOperator::True | RealSyntaxOperator::False
    ) {
        return Err(error(
            form,
            RealSyntaxErrorKind::Arity {
                expected_min: 0,
                expected_max: Some(0),
                actual: count,
            },
        ));
    }
    Ok((operator, count, items.get(1).index()))
}

pub(super) fn divisibility_index(
    form: Node<'_>,
) -> Result<(ExactInteger, Arc<str>), RealSyntaxOutcome> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    let head = items.get(0);
    let NodeKind::List(indexed) = head.kind() else {
        return Err(error(
            head,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        ));
    };
    if indexed.len() != 3 {
        return Err(error(
            head,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        ));
    }
    let NodeKind::Atom(name) = indexed.get(1).kind() else {
        return Err(error(head, RealSyntaxErrorKind::NonSymbolHead));
    };
    if name.text() != "divisible" {
        return Err(error(
            head,
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(name.text()),
            },
        ));
    }
    let index_form = indexed.get(2);
    let NodeKind::Atom(token) = index_form.kind() else {
        return Err(error(
            index_form,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        ));
    };
    if token.kind() != TokenKind::Numeral {
        return Err(error(
            index_form,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        ));
    }
    let index = ExactInteger::parse(token.text()).map_err(|_| {
        error(
            index_form,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        )
    })?;
    if index.is_zero() {
        return Err(error(
            index_form,
            RealSyntaxErrorKind::InvalidIndex {
                name: Arc::from("divisible"),
            },
        ));
    }
    Ok((index, Arc::from(token.text())))
}

pub(super) fn is_annotation(form: Node<'_>) -> bool {
    first_text(form) == Some("!")
}

pub(super) fn annotation_operands(
    form: Node<'_>,
    allow_patterns: bool,
) -> Result<Vec<usize>, RealSyntaxOutcome> {
    annotation_attributes(form, allow_patterns)?;
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    let mut operands = vec![items.get(1).index()];
    let mut attributes = items.iter().skip(2).peekable();
    while let Some(attribute) = attributes.next() {
        let value = attributes.peek().copied().filter(
            |value| !matches!(value.kind(), NodeKind::Atom(t) if t.kind() == TokenKind::Keyword),
        );
        if let Some(value) = value {
            if matches!(attribute.kind(), NodeKind::Atom(t) if t.text() == ":pattern") {
                let NodeKind::List(terms) = value.kind() else {
                    unreachable!()
                };
                operands.extend(terms.iter().map(|term| term.index()));
            }
            attributes.next();
        }
    }
    Ok(operands)
}

pub(super) fn annotation_attributes(
    form: Node<'_>,
    allow_patterns: bool,
) -> Result<Vec<SExpr>, RealSyntaxOutcome> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    if items.len() < 3 {
        return Err(error(form, RealSyntaxErrorKind::MalformedAnnotation));
    }
    let mut items = items.iter().skip(2).peekable();
    let mut attributes = Vec::new();
    while let Some(attribute) = items.next() {
        let NodeKind::Atom(token) = attribute.kind() else {
            return Err(error(attribute, RealSyntaxErrorKind::MalformedAnnotation));
        };
        if token.kind() != TokenKind::Keyword {
            return Err(error(attribute, RealSyntaxErrorKind::MalformedAnnotation));
        }
        if token.text() == ":pattern" && !allow_patterns {
            return Err(error(
                attribute,
                RealSyntaxErrorKind::OutsideLogic {
                    name: Arc::from(":pattern"),
                },
            ));
        }
        attributes.push(attribute.to_sexpr());
        if let Some(value) = items.peek().copied().filter(
            |value| !matches!(value.kind(), NodeKind::Atom(t) if t.kind() == TokenKind::Keyword),
        ) {
            if token.text() == ":pattern"
                && !matches!(value.kind(), NodeKind::List(terms) if !terms.is_empty())
            {
                return Err(error(value, RealSyntaxErrorKind::MalformedAnnotation));
            }
            if token.text() == ":named"
                && !matches!(value.kind(), NodeKind::Atom(t) if matches!(t.kind(), TokenKind::SimpleSymbol | TokenKind::QuotedSymbol))
            {
                return Err(error(value, RealSyntaxErrorKind::MalformedAnnotation));
            }
            attributes.push(value.to_sexpr());
            items.next();
        } else if matches!(token.text(), ":named" | ":pattern") {
            return Err(error(attribute, RealSyntaxErrorKind::MalformedAnnotation));
        }
    }
    Ok(attributes)
}

pub(super) fn has_named_attribute(form: Node<'_>) -> bool {
    let NodeKind::List(items) = form.kind() else {
        return false;
    };
    items.iter().skip(2).any(|node| matches!(node.kind(),NodeKind::Atom(token) if token.kind()==TokenKind::Keyword && token.text()==":named"))
}
