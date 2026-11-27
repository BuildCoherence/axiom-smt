use super::*;
use crate::elaboration::bv_syntax::{self as bv, public};
use crate::reader::Syntax;
use crate::term::BitVectorOperator as O;

pub(super) fn head_token(form: &SExpr) -> &Token {
    let SExprKind::List(items) = &form.kind else {
        unreachable!()
    };
    let SExprKind::Atom(token) = &items[0].kind else {
        unreachable!()
    };
    token
}

pub(super) fn indexed(form: &SExpr) -> Result<O, DefinitionError> {
    if !matches!(&form.kind, SExprKind::List(items) if items.len() >= 2) {
        return Err(error(&form.span, DefinitionErrorKind::MalformedCommand));
    }
    let syntax = Syntax::from_tree(form);
    bv::indexed(syntax.root()).map_err(|failure| {
        error(
            &form.span,
            DefinitionErrorKind::UnsupportedTerm(format!("{failure:?}")),
        )
    })
}

impl Builder<'_> {
    pub(super) fn bit_vector_literal(
        &mut self,
        form: &SExpr,
    ) -> Result<Option<usize>, DefinitionError> {
        if !self.session.config().logic.is_quantified_bit_vector() {
            return Ok(None);
        }
        let literal = match &form.kind {
            SExprKind::Atom(token) => {
                matches!(token.kind, TokenKind::Binary | TokenKind::Hexadecimal)
            }
            SExprKind::List(items) => {
                items.len() == 3
                    && matches!(&items[0].kind, SExprKind::Atom(token) if token.kind == TokenKind::Reserved && token.text == "_")
                    && matches!(&items[1].kind, SExprKind::Atom(token) if token.text.starts_with("bv"))
            }
        };
        if !literal {
            return Ok(None);
        }
        let syntax = Syntax::from_tree(form);
        let root = syntax.root();
        let prepared = bv::prepare(
            root,
            &bv::Environment::default(),
            &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
            usize::MAX,
        )
        .map_err(|failure| {
            error(
                &form.span,
                DefinitionErrorKind::UnsupportedTerm(format!("{failure:?}")),
            )
        })?;
        let node = &prepared.nodes[prepared.root];
        let (bv::Kind::Literal(value), bv::Sort::BitVector(width)) = (&node.kind, node.sort) else {
            return Err(error(&form.span, DefinitionErrorKind::MalformedCommand));
        };
        let term = self
            .session
            .bit_vector_literal(&value.to_string(), width.get())
            .map_err(|failure| error(&form.span, DefinitionErrorKind::Session(failure)))?;
        let view = self
            .session
            .term(term)
            .map_err(|failure| error(&form.span, DefinitionErrorKind::Session(failure)))?;
        let (sort, operator) = (view.sort, view.operator);
        Ok(Some(self.push_node(
            &form.span,
            sort,
            TemplateOperator::Core(operator),
            Vec::new(),
        )))
    }

    pub(super) fn bit_vector_application(
        &mut self,
        form: &SExpr,
        operator: O,
        arguments: Vec<usize>,
    ) -> Result<usize, DefinitionError> {
        let (minimum, maximum) = operator.arity();
        if arguments.len() < minimum || maximum.is_some_and(|maximum| arguments.len() > maximum) {
            return Err(error(
                &form.span,
                DefinitionErrorKind::Arity {
                    expected: maximum
                        .filter(|&maximum| maximum == minimum)
                        .map_or(Arity::AtLeast(minimum), Arity::Exact),
                    actual: arguments.len(),
                },
            ));
        }
        if operator == O::Equal && arguments.len() > 2 {
            let mut pairs = Vec::new();
            for pair in arguments.windows(2) {
                pairs.push(self.bit_vector_application(form, O::Equal, pair.to_vec())?);
            }
            return self.bit_vector_application(form, O::And, pairs);
        }
        if operator.left_associative() && arguments.len() > 2 {
            let mut result = arguments[0];
            for &right in &arguments[1..] {
                result = self.bit_vector_application(form, operator, vec![result, right])?;
            }
            return Ok(result);
        }
        if operator == O::Implies && arguments.len() > 2 {
            let mut result = *arguments.last().unwrap();
            for &left in arguments[..arguments.len() - 1].iter().rev() {
                result = self.bit_vector_application(form, operator, vec![left, result])?;
            }
            return Ok(result);
        }
        let sorts: Vec<_> = arguments
            .iter()
            .map(|&index| self.nodes[index].sort)
            .collect();
        let (operator, result) = if let Some(ground) = public::ground_operator(operator) {
            let (_, result) = self
                .core_operator(operator.name(), &sorts, &form.span)?
                .unwrap();
            (ground, result)
        } else {
            let operator = self
                .session
                .bit_vector_template_operator(operator, &sorts)
                .map_err(|failure| error(&form.span, DefinitionErrorKind::Session(failure)))?;
            let Operator::BitVector(handle) = operator else {
                unreachable!()
            };
            let descriptor = self
                .session
                .bit_vector_descriptor(handle)
                .map_err(|failure| error(&form.span, DefinitionErrorKind::Session(failure)))?;
            (operator, descriptor.result)
        };
        Ok(self.push_node(
            &form.span,
            result,
            TemplateOperator::Core(operator),
            arguments,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reader::{ReadOutcome, SExprReader};

    #[test]
    fn malformed_bv_definition_operators_do_not_register_a_partial_template() {
        let mut session = Session::try_with_config(crate::query::SessionConfig {
            logic: crate::query::Logic::Bv,
            ..Default::default()
        })
        .unwrap();
        for body in [
            "(() #b0)",
            "((_ extract) #b0)",
            "((_ extract 4 0) #b0)",
            "(bvadd #b0 #b00)",
            "(_ bv2 1)",
        ] {
            let source = format!("(define-fun broken () (_ BitVec 1) {body})");
            let mut reader = SExprReader::new("bit-vector-definition");
            reader.feed(source.as_bytes()).unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("one definition")
            };
            let before = session.stats();
            assert!(define_fun(&mut session, form).is_err(), "{body}");
            assert!(session.lookup_definition("broken").is_err());
            assert_eq!(session.stats(), before);
        }
    }
}
