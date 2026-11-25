use super::*;

pub(super) fn contains(session: &Session, root: Node<'_>) -> bool {
    if !session.config().logic.is_quantified_bit_vector() {
        return false;
    }
    if session.has_quantified_definitions() {
        return true;
    }
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if let NodeKind::List(items) = node.kind() {
            if items.first().is_some_and(|head| {
                matches!(head.kind(), NodeKind::Atom(token)
                    if token.kind() == TokenKind::Reserved
                    && matches!(token.text(), "forall" | "exists"))
            }) {
                return true;
            }
            pending.extend(items.iter());
        }
    }
    false
}

pub(super) fn literal(
    batch: &mut TermBatch<'_>,
    form: Node<'_>,
) -> Result<Option<u32>, ElaborateError> {
    if !batch.bit_vector_logic() {
        return Ok(None);
    }
    let is_literal = match form.kind() {
        NodeKind::Atom(token) => matches!(token.kind(), TokenKind::Binary | TokenKind::Hexadecimal),
        NodeKind::List(items) => {
            items.len() == 3
                && matches!(items.get(0).kind(), NodeKind::Atom(token) if token.kind() == TokenKind::Reserved && token.text() == "_")
                && matches!(items.get(1).kind(), NodeKind::Atom(token) if token.text().starts_with("bv"))
        }
    };
    if !is_literal {
        return Ok(None);
    }
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let prepared = bv_syntax::prepare(
        form,
        &bv_syntax::Environment::default(),
        &control,
        usize::MAX,
    )
    .map_err(|failure| bv_syntax::public::prepared_failure(form, failure))?;
    let node = &prepared.nodes[prepared.root];
    let (bv_syntax::Kind::Literal(value), bv_syntax::Sort::BitVector(width)) =
        (&node.kind, node.sort)
    else {
        return Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::BitVector("invalid literal".into()),
        });
    };
    batch
        .bit_vector_literal(&value.to_string(), width.get())
        .map(Some)
        .map_err(|error| session_error(form, error))
}

pub(super) fn sort(batch: &mut TermBatch<'_>, form: Node<'_>) -> Result<Sort, ElaborateError> {
    if let NodeKind::Atom(token) = form.kind() {
        return batch
            .lookup_sort(token.text())
            .map_err(|error| session_error(form, error));
    }
    let sort = bv_syntax::sort(form).map_err(|error| {
        bv_syntax::public::prepared_failure(form, bv_syntax::Failure::Invalid(error))
    })?;
    let bv_syntax::Sort::BitVector(width) = sort else {
        return Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::MalformedQuantifier,
        });
    };
    batch
        .bit_vector_sort(width.get())
        .map_err(|error| session_error(form, error))
}
