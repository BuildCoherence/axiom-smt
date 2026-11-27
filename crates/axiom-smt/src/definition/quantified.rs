use super::{error, DefinitionError, DefinitionErrorKind};
use crate::reader::{SExpr, SExprKind, TokenKind};

pub(super) fn annotation<'a>(
    form: &SExpr,
    items: &'a [SExpr],
) -> Result<(Vec<&'a SExpr>, Vec<usize>), DefinitionError> {
    let malformed = || error(&form.span, DefinitionErrorKind::MalformedCommand);
    if items.len() < 3 {
        return Err(malformed());
    }
    let mut operands = vec![&items[1]];
    let mut sizes = Vec::new();
    let mut position = 2;
    while position < items.len() {
        let SExprKind::Atom(keyword) = &items[position].kind else {
            return Err(malformed());
        };
        if keyword.kind != TokenKind::Keyword {
            return Err(malformed());
        }
        position += 1;
        let value = items.get(position).filter(|value| {
            !matches!(&value.kind, SExprKind::Atom(token) if token.kind == TokenKind::Keyword)
        });
        if value.is_some() {
            position += 1;
        }
        match keyword.text.as_str() {
            ":named" => {
                return Err(error(
                    &keyword.span,
                    DefinitionErrorKind::UnsupportedTerm(keyword.text.clone()),
                ))
            }
            ":pattern" => {
                let Some(SExpr {
                    kind: SExprKind::List(terms),
                    ..
                }) = value
                else {
                    return Err(malformed());
                };
                if terms.is_empty() {
                    return Err(malformed());
                }
                operands.extend(terms.iter());
                sizes.push(terms.len());
            }
            _ => {}
        }
    }
    Ok((operands, sizes))
}
