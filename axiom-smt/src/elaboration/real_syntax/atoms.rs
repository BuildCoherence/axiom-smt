use super::literals::exact_number;
use super::model::*;
use super::prepare::{error, outside_logic, push_app, push_literal, LocalEnv};
use crate::exact::ExactInteger;
use crate::reader::{TokenKind, TokenRef};
use std::sync::Arc;

/// Prepares a bare atom; returns the node id it denotes, or an error.
pub(super) fn prepare_atom(
    token: &TokenRef,
    local: &LocalEnv,
    env: &RealSyntaxEnvironment,
    nodes: &mut Vec<PreparedRealSyntaxNode>,
) -> Result<usize, RealSyntaxOutcome> {
    match token.kind() {
        TokenKind::Numeral | TokenKind::Decimal => {
            if env.logic.is_integer() {
                if token.kind() == TokenKind::Decimal {
                    return Err(error(
                        token.node(),
                        RealSyntaxErrorKind::OutsideLogic {
                            name: Arc::from("decimal"),
                        },
                    ));
                }
                let value = ExactInteger::parse(token.text())
                    .map_err(|_| error(token.node(), RealSyntaxErrorKind::MalformedLiteral))?;
                let id = nodes.len();
                nodes.push(PreparedRealSyntaxNode::IntegerLiteral {
                    value,
                    spelling: Arc::from(token.text()),
                });
                return Ok(id);
            }
            let value = exact_number(token.text())
                .map_err(|_| error(token.node(), RealSyntaxErrorKind::MalformedLiteral))?;
            Ok(push_literal(nodes, value, Arc::from(token.text())))
        }
        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
            let text = token.text();
            if let Some(id) = local.get(text) {
                return Ok(id);
            }
            match super::heads::admitted(text, env) {
                Some(RealSyntaxOperator::True) => Ok(push_app(
                    nodes,
                    RealSyntaxOperator::True,
                    Vec::new(),
                    RealSyntaxSort::Boolean,
                )),
                Some(RealSyntaxOperator::False) => Ok(push_app(
                    nodes,
                    RealSyntaxOperator::False,
                    Vec::new(),
                    RealSyntaxSort::Boolean,
                )),
                Some(_) => Err(error(
                    token.node(),
                    RealSyntaxErrorKind::OutsideLogic {
                        name: Arc::from(text),
                    },
                )),
                None => {
                    if let Some(id) = local.get(text) {
                        return Ok(id);
                    }
                    if let Some(&id) = env.definition_by_name.get(text) {
                        let definition = &env.definitions[id];
                        if definition.params.is_empty() {
                            return Ok(push_app(
                                nodes,
                                RealSyntaxOperator::DefinedFunction(id),
                                Vec::new(),
                                definition.result_sort,
                            ));
                        }
                        return Err(error(
                            token.node(),
                            RealSyntaxErrorKind::Arity {
                                expected_min: definition.params.len(),
                                expected_max: Some(definition.params.len()),
                                actual: 0,
                            },
                        ));
                    }
                    if let Some(&id) = env.symbol_by_name.get(text) {
                        let symbol = &env.symbols[id];
                        if symbol.arg_sorts.is_empty() {
                            return Ok(push_app(
                                nodes,
                                RealSyntaxOperator::Symbol(id),
                                Vec::new(),
                                symbol.result_sort,
                            ));
                        }
                        return Err(error(
                            token.node(),
                            RealSyntaxErrorKind::Arity {
                                expected_min: symbol.arg_sorts.len(),
                                expected_max: Some(symbol.arg_sorts.len()),
                                actual: 0,
                            },
                        ));
                    }
                    if outside_logic(text, env.logic) {
                        return Err(error(
                            token.node(),
                            RealSyntaxErrorKind::OutsideLogic {
                                name: Arc::from(text),
                            },
                        ));
                    }
                    Err(error(token.node(), RealSyntaxErrorKind::UnknownSymbol))
                }
            }
        }
        TokenKind::Reserved => Err(error(
            token.node(),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(token.text()),
            },
        )),
        TokenKind::Keyword => Err(error(
            token.node(),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(token.text()),
            },
        )),
        TokenKind::Binary | TokenKind::Hexadecimal | TokenKind::String
            if env.logic.is_integer() =>
        {
            Err(error(
                token.node(),
                RealSyntaxErrorKind::OutsideLogic {
                    name: Arc::from(match token.kind() {
                        TokenKind::Binary => "binary",
                        TokenKind::Hexadecimal => "hexadecimal",
                        _ => "string",
                    }),
                },
            ))
        }
        _ => Err(error(token.node(), RealSyntaxErrorKind::MalformedLiteral)),
    }
}
