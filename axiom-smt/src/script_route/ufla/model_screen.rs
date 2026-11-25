use crate::reader::{SExpr, SExprKind, TokenKind};

use super::term;

/// Omitted assertions must not supply labels used by the remaining commands.
pub(super) fn can_screen(command: &SExpr) -> bool {
    let mut remaining = 4096usize;
    let mut pending = vec![command];
    while let Some(form) = pending.pop() {
        if remaining == 0 {
            return false;
        }
        remaining -= 1;
        match &form.kind {
            SExprKind::Atom(token)
                if token.kind == TokenKind::Keyword && token.text == ":named" =>
            {
                return false;
            }
            SExprKind::List(items) => {
                if items.len() > remaining.saturating_sub(pending.len()) {
                    return false;
                }
                pending.extend(items);
            }
            _ => {}
        }
    }
    true
}

/// All context commands keep their order; only root-level assertions are omitted.
pub(super) fn commands<'a>(source: &[&'a SExpr], root_commands: usize) -> Vec<&'a SExpr> {
    source
        .iter()
        .enumerate()
        .filter(|(index, form)| {
            *index >= root_commands
                || term::list(form).is_none_or(|parts| term::atom(&parts[0]) != Some("assert"))
        })
        .map(|(_, form)| *form)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::script_route::ufla::judge;

    fn forms(source: &str) -> Vec<SExpr> {
        let mut reader = SExprReader::new("test");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut forms = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            forms.push(form);
        }
        forms
    }

    #[test]
    fn a_branch_screen_keeps_definition_order_and_rejects_a_false_child() {
        let forms = forms(
            "(declare-const x Int)(assert (= x 7))
             (define-fun f ((a Int)) Int (+ x a))(assert (= (f 1) 8))",
        );
        let source: Vec<_> = forms.iter().collect();
        let screen = commands(&source, 3);
        assert_eq!(screen.len(), 3);
        assert!(judge::judge(&source, "((define-fun x () Int 7))").is_ok());
        assert!(judge::judge(&screen, "((define-fun x () Int 7))").is_ok());
        assert!(judge::judge(&screen, "((define-fun x () Int 0))").is_err());
        assert!(judge::judge(&source, "((define-fun x () Int 0))").is_err());
    }

    #[test]
    fn passing_the_branch_screen_does_not_validate_omitted_roots() {
        let forms = forms(
            "(declare-const x Int)(assert (= x 7))
             (define-fun f ((a Int)) Int (+ x a))(assert (= (f 1) 1))",
        );
        let source: Vec<_> = forms.iter().collect();
        assert!(judge::judge(&commands(&source, 3), "((define-fun x () Int 0))").is_ok());
        assert!(judge::judge(&source, "((define-fun x () Int 0))").is_err());
    }

    #[test]
    fn labels_in_assertions_or_called_definitions_disable_screening() {
        for source in [
            "(assert (! true :named b))(assert b)",
            "(define-fun f ((x Int)) Bool (! true :named b))(assert (f 0))(assert b)",
        ] {
            let forms = forms(source);
            let source: Vec<_> = forms.iter().collect();
            assert!(forms.iter().any(|form| !can_screen(form)));
            assert!(judge::judge(&source, "()").is_ok());
            assert!(judge::judge(&commands(&source, source.len() - 1), "()").is_err());
        }
        assert!(can_screen(&forms("(assert (= |:named| |:named|))")[0]));
    }

    #[test]
    fn screening_metadata_has_a_fixed_syntax_budget() {
        let large = format!("(assert (and {}))", "true ".repeat(4096));
        assert!(!can_screen(&forms(&large)[0]));
        assert!(can_screen(&forms("(assert (and true true))")[0]));
    }
}
