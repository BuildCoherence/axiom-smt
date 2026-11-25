use super::super::model::*;
use super::error;
use crate::reader::{TokenKind, TokenRef};
use std::sync::Arc;

pub(in super::super) fn admitted_operator(text: &str) -> Option<RealSyntaxOperator> {
    Some(match text {
        "true" => RealSyntaxOperator::True,
        "false" => RealSyntaxOperator::False,
        "not" => RealSyntaxOperator::Not,
        "and" => RealSyntaxOperator::And,
        "or" => RealSyntaxOperator::Or,
        "xor" => RealSyntaxOperator::Xor,
        "=>" => RealSyntaxOperator::Implies,
        "=" => RealSyntaxOperator::Equal,
        "distinct" => RealSyntaxOperator::Distinct,
        "ite" => RealSyntaxOperator::Ite,
        "+" => RealSyntaxOperator::Add,
        "-" => RealSyntaxOperator::Sub,
        "*" => RealSyntaxOperator::Mul,
        "/" => RealSyntaxOperator::Div,
        "<" => RealSyntaxOperator::Lt,
        "<=" => RealSyntaxOperator::Leq,
        ">" => RealSyntaxOperator::Gt,
        ">=" => RealSyntaxOperator::Geq,
        _ => return None,
    })
}
pub(in super::super) fn operator_arity(operator: RealSyntaxOperator) -> (usize, Option<usize>) {
    match operator {
        RealSyntaxOperator::True | RealSyntaxOperator::False => (0, Some(0)),
        RealSyntaxOperator::Not => (1, Some(1)),
        RealSyntaxOperator::Mod => (2, Some(2)),
        RealSyntaxOperator::Div | RealSyntaxOperator::IntegerDiv | RealSyntaxOperator::Implies => {
            (2, None)
        }
        RealSyntaxOperator::Abs | RealSyntaxOperator::Divisible => (1, Some(1)),
        RealSyntaxOperator::Ite => (3, Some(3)),
        RealSyntaxOperator::Add | RealSyntaxOperator::Mul => (2, None),
        RealSyntaxOperator::Sub => (1, None),
        RealSyntaxOperator::Lt
        | RealSyntaxOperator::Leq
        | RealSyntaxOperator::Gt
        | RealSyntaxOperator::Geq
        | RealSyntaxOperator::Equal
        | RealSyntaxOperator::Distinct
        | RealSyntaxOperator::And
        | RealSyntaxOperator::Or
        | RealSyntaxOperator::Xor => (2, None),
        RealSyntaxOperator::Symbol(_) | RealSyntaxOperator::DefinedFunction(_) => (0, None),
    }
}
// Names outside an arithmetic logic: (name, outside the Real dialect, outside the Integer dialect).
const OUTSIDE_NAMES: &[(&str, bool, bool)] = &[
    ("Int", true, false),
    ("Real", false, true),
    ("to_int", true, true),
    ("to_real", true, true),
    ("is_int", true, true),
    ("abs", true, false),
    ("div", true, false),
    ("mod", true, false),
    ("floor", true, false),
    ("ceil", true, false),
    ("round", true, false),
    ("truncate", true, false),
    ("int-to-real", true, false),
    ("/", false, true),
    ("^", false, true),
    ("pow", false, true),
    ("forall", true, true),
    ("exists", true, true),
    ("match", false, true),
    ("lambda", false, true),
    ("select", true, true),
    ("store", true, true),
    ("const", false, true),
    ("Array", true, true),
    ("String", true, true),
    ("RegLan", false, true),
    ("Float", true, false),
    ("FloatingPoint", false, true),
    ("BitVector", true, false),
    ("BitVec", false, true),
    ("concat", false, true),
    ("extract", false, true),
];
// Name prefixes outside the Integer dialect only.
const OUTSIDE_INTEGER_PREFIXES: &[&str] = &["bv", "fp.", "str."];

fn outside_columns(text: &str) -> (bool, bool) {
    let (real, integer) = OUTSIDE_NAMES
        .iter()
        .find(|(name, _, _)| *name == text)
        .map_or((false, false), |&(_, real, integer)| (real, integer));
    let prefixed = OUTSIDE_INTEGER_PREFIXES
        .iter()
        .any(|prefix| text.starts_with(prefix));
    (real, integer || prefixed)
}
/// Whether a function or constant name lies outside the logic.
pub(in super::super) fn outside_logic(text: &str, logic: RealSyntaxLogic) -> bool {
    let (real, integer) = outside_columns(text);
    real || (logic.is_integer() && integer)
}
/// Whether a sort name lies outside the Integer dialect.
pub(in super::super) fn outside_integer_sort(text: &str) -> bool {
    outside_columns(text).1
}
pub(in super::super) fn classify_head(
    token: &TokenRef,
    env: &RealSyntaxEnvironment,
) -> Result<RealSyntaxOperator, RealSyntaxOutcome> {
    let text = token.text();
    if let Some(operator) = super::super::heads::admitted(text, env) {
        return Ok(operator);
    }
    if token.kind() == TokenKind::Reserved || (env.logic.is_integer() && text == "/") {
        return Err(error(
            token.node(),
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from(text),
            },
        ));
    }
    if let Some(&id) = env.definition_by_name.get(text) {
        return Ok(RealSyntaxOperator::DefinedFunction(id));
    }
    if let Some(&id) = env.symbol_by_name.get(text) {
        return Ok(RealSyntaxOperator::Symbol(id));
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
