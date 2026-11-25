use std::collections::HashSet;
use std::rc::Rc;

use super::term::{atom, list, reserved};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Syntax, TokenKind};
use crate::script_route::{Decision, ScriptDriver};

fn numeric_sort(sort: &SExpr, real: bool, bv: bool) -> bool {
    if bv {
        super::mixed::sort(sort, &super::sort::Aliases::default(), false).is_ok()
    } else {
        super::term::sort_of(sort, real).is_ok()
    }
}

fn mentions(expr: &SExpr, blocked: &HashSet<String>) -> bool {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match &expr.kind {
            SExprKind::Atom(token)
                if matches!(
                    token.kind,
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) && blocked.contains(&token.text) =>
            {
                return true
            }
            SExprKind::List(items) => pending.extend(items),
            _ => {}
        }
    }
    false
}

fn subset<'a>(commands: &'a [&SExpr], real: bool, bv: bool) -> Option<Vec<&'a SExpr>> {
    let mut blocked = HashSet::new();
    let mut declarations = Vec::new();
    let mut definitions = Vec::new();
    for command in commands {
        let items = list(command)?;
        match items.first().and_then(reserved)? {
            "declare-datatype" | "declare-datatypes" => {
                let mut pending = vec![*command];
                while let Some(expr) = pending.pop() {
                    match &expr.kind {
                        SExprKind::Atom(token)
                            if matches!(
                                token.kind,
                                crate::reader::TokenKind::SimpleSymbol
                                    | crate::reader::TokenKind::QuotedSymbol
                            ) =>
                        {
                            if !matches!(token.text.as_str(), "Bool" | "Int" | "Real" | "BitVec") {
                                blocked.insert(token.text.clone());
                            }
                        }
                        SExprKind::List(items) => pending.extend(items),
                        _ => {}
                    }
                }
            }
            "declare-const" | "declare-fun" => {
                let n = atom(items.get(1)?)?;
                let supported = match items {
                    [_, _, result] => numeric_sort(result, real, bv),
                    [_, _, arguments, result] => {
                        let SExprKind::List(arguments) = &arguments.kind else {
                            return None;
                        };
                        numeric_sort(result, real, bv)
                            && arguments.iter().all(|s| numeric_sort(s, real, bv))
                    }
                    _ => return None,
                };
                if supported {
                    declarations.push(*command);
                } else {
                    blocked.insert(n.to_owned());
                }
            }
            "define-fun" => {
                let [_, n, parameters, result, body] = items else {
                    return None;
                };
                let SExprKind::List(parameters) = &parameters.kind else {
                    return None;
                };
                let supported = numeric_sort(result, real, bv)
                    && parameters
                        .iter()
                        .all(|p| matches!(list(p), Some([_, sort]) if numeric_sort(sort,real,bv)));
                if supported {
                    definitions.push((atom(n)?.to_owned(), *command, body));
                } else {
                    blocked.insert(atom(n)?.to_owned());
                }
            }
            "declare-sort" | "define-sort" => {
                blocked.insert(atom(items.get(1)?)?.to_owned());
            }
            _ => {}
        }
    }
    loop {
        let before = blocked.len();
        for (n, _, body) in &definitions {
            if mentions(body, &blocked) {
                blocked.insert(n.clone());
            }
        }
        if before == blocked.len() {
            break;
        }
    }
    let mut selected = declarations;
    selected.extend(
        definitions
            .into_iter()
            .filter(|(n, _, _)| !blocked.contains(n))
            .map(|(_, form, _)| form),
    );
    selected.extend(
        commands
            .iter()
            .filter(|form| {
                list(form).is_some_and(|items| items.first().and_then(reserved) == Some("assert"))
                    && !mentions(form, &blocked)
            })
            .copied(),
    );
    Some(selected)
}

pub(super) fn unsat(
    commands: &[&SExpr],
    control: &Rc<CheckControl>,
    real: bool,
    bv: bool,
    nonlinear: bool,
) -> Option<UnsatEvidenceLevel> {
    let selected = subset(commands, real, bv)?;
    control.poll().ok()?;
    if bv {
        return match super::mixed::native(&selected, crate::query::Logic::QfUfBv, control).ok()? {
            Err(level) if level.satisfies(UnsatEvidenceLevel::Lemma) && control.poll().is_ok() => {
                Some(level)
            }
            _ => None,
        };
    }
    let logic = match (real, nonlinear) {
        (true, _) => "QF_UFLRA",
        (_, true) => "QF_UFNIA",
        _ => "QF_UFLIA",
    };
    let mut driver = super::Driver::new(logic)?;
    for form in selected {
        let syntax = Syntax::from_tree(form);
        driver.command(syntax.root(), control).ok()?;
    }
    if !matches!(driver.check(control.clone()).ok()?, Decision::Unsat) {
        return None;
    }
    control.poll().ok()?;
    driver
        .unsat_level
        .filter(|level| level.satisfies(UnsatEvidenceLevel::Lemma))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::reader::{FormReader, ReadOutcome};

    fn checked(source: &str, real: bool, bv: bool) -> bool {
        let mut reader = FormReader::new("pure-subset");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut forms = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            forms.push(form.to_sexpr());
        }
        unsat(
            &forms.iter().collect::<Vec<_>>(),
            &Rc::new(CheckControl::new(&CheckLimits::default())),
            real,
            bv,
            false,
        )
        .is_some()
    }

    #[test]
    fn unchanged_pure_assertions_have_existing_checked_refutations() {
        for (sort, value, real, bv) in [
            ("Int", "1", false, false),
            ("Real", "1.0", true, false),
            ("(_ BitVec 4)", "#b0001", false, true),
        ] {
            assert!(checked(&format!("(declare-datatype D ((d (field {sort})))) (declare-const x {sort}) (declare-const a D) (assert (= x {value})) (assert (not (= x {value}))) (assert (= a (d x)))"),real,bv));
        }
    }

    #[test]
    fn mixed_assertions_and_definitions_never_become_subset_premises() {
        assert!(!checked("(declare-datatype D ((d (field Int)))) (declare-const x D) (define-fun p () Bool (= x (d 1))) (assert p) (assert (not p))",false,false));
        assert!(!checked(
            "(declare-datatype D ((d (field Int)))) (assert (not (= (d 1) (d 1))))",
            false,
            false
        ));
    }
}
