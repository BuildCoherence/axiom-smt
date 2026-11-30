use std::collections::{HashMap, HashSet};

use crate::reader::{SExpr, SExprKind, TokenKind};

use super::term::{atom, list};

#[cfg(test)]
pub(super) fn prepare(
    levels: &[Vec<SExpr>],
    global_names: &HashSet<usize>,
    declarations: bool,
) -> Result<Vec<Vec<SExpr>>, String> {
    prepare_if_ground(levels, global_names, declarations)?.ok_or_else(|| "a live quantifier".into())
}

pub(super) fn prepare_if_ground(
    levels: &[Vec<SExpr>],
    global_names: &HashSet<usize>,
    declarations: bool,
) -> Result<Option<Vec<Vec<SExpr>>>, String> {
    let kept = retained(levels, global_names, declarations);
    for (command, &keep) in levels.iter().flatten().zip(&kept) {
        if keep && quantified(command) {
            return Ok(None);
        }
    }
    Ok(Some(select(levels, kept)))
}

pub(super) fn prepare_definitions(
    levels: &[Vec<SExpr>],
    global_names: &HashSet<usize>,
    declarations: bool,
) -> Vec<Vec<SExpr>> {
    select(levels, retained(levels, global_names, declarations))
}

fn retained(levels: &[Vec<SExpr>], global_names: &HashSet<usize>, declarations: bool) -> Vec<bool> {
    let commands: Vec<_> = levels.iter().flatten().collect();
    let mut needed = HashSet::new();
    let mut kept = vec![true; commands.len()];
    for (index, command) in commands.iter().enumerate() {
        if definition(command, declarations).is_none() && !global_names.contains(&index) {
            symbols(command, &mut needed);
        }
    }
    for (index, command) in commands.iter().enumerate() {
        kept[index] = definition(command, declarations).is_none() && !global_names.contains(&index);
    }
    loop {
        let mut changed = false;
        for (index, command) in commands.iter().enumerate() {
            if !kept[index]
                && (definition(command, declarations).is_some_and(|name| needed.contains(name))
                    || needed_label(command, &needed))
            {
                kept[index] = true;
                symbols(command, &mut needed);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    kept
}

fn select(levels: &[Vec<SExpr>], kept: Vec<bool>) -> Vec<Vec<SExpr>> {
    let mut kept = kept.into_iter();
    levels
        .iter()
        .map(|level| {
            level
                .iter()
                .filter(|_| kept.next().expect("one entry per command"))
                .cloned()
                .collect()
        })
        .collect()
}

fn definition(command: &SExpr, declarations: bool) -> Option<&str> {
    match list(command)? {
        [head, name, _, _, _] if atom(head) == Some("define-fun") => atom(name),
        [head, name, arguments, result]
            if declarations
                && atom(head) == Some("declare-fun")
                && list(arguments)?.iter().all(builtin_sort)
                && list(arguments)?
                    .iter()
                    .any(|sort| atom(sort) == Some("Bool"))
                && builtin_sort(result) =>
        {
            atom(name)
        }
        _ => None,
    }
}

fn builtin_sort(sort: &SExpr) -> bool {
    matches!(&sort.kind, SExprKind::Atom(token)
        if token.kind == TokenKind::SimpleSymbol
            && matches!(token.text.as_str(), "Bool" | "Int" | "Real"))
}

fn symbols<'a>(command: &'a SExpr, names: &mut HashSet<&'a str>) {
    enum Task<'a> {
        Visit(&'a SExpr),
        Bind(Vec<&'a str>, &'a SExpr),
        Unbind(Vec<&'a str>),
    }
    let Some(items) = list(command) else {
        return;
    };
    let mut todo = match items {
        [head, _, params, _, body] if atom(head) == Some("define-fun") => {
            let params = list(params)
                .into_iter()
                .flatten()
                .filter_map(|param| list(param)?.first().and_then(atom))
                .collect();
            vec![Task::Bind(params, body)]
        }
        [head, body] if atom(head) == Some("assert") => vec![Task::Visit(body)],
        _ => vec![Task::Visit(command)],
    };
    let mut bound = HashMap::<&str, usize>::new();
    while let Some(task) = todo.pop() {
        match task {
            Task::Bind(names, body) => {
                for name in &names {
                    *bound.entry(name).or_default() += 1;
                }
                todo.push(Task::Unbind(names));
                todo.push(Task::Visit(body));
            }
            Task::Unbind(names) => {
                for name in names {
                    let count = bound.get_mut(name).expect("a bound name");
                    *count -= 1;
                    if *count == 0 {
                        bound.remove(name);
                    }
                }
            }
            Task::Visit(term) => match &term.kind {
                SExprKind::Atom(token)
                    if matches!(
                        token.kind,
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ) && !bound.contains_key(token.text.as_str()) =>
                {
                    names.insert(token.text.as_str());
                }
                SExprKind::List(items) => match items.as_slice() {
                    [head, bindings, body] if atom(head) == Some("let") => {
                        let bindings: Vec<_> = list(bindings)
                            .into_iter()
                            .flatten()
                            .filter_map(|binding| match list(binding)? {
                                [name, value] => Some((atom(name)?, value)),
                                _ => None,
                            })
                            .collect();
                        todo.push(Task::Bind(
                            bindings.iter().map(|(name, _)| *name).collect(),
                            body,
                        ));
                        todo.extend(
                            bindings
                                .into_iter()
                                .rev()
                                .map(|(_, value)| Task::Visit(value)),
                        );
                    }
                    [head, inner, ..] if atom(head) == Some("!") => todo.push(Task::Visit(inner)),
                    _ => todo.extend(items.iter().rev().map(Task::Visit)),
                },
                _ => {}
            },
        }
    }
}

fn needed_label(term: &SExpr, names: &HashSet<&str>) -> bool {
    let mut todo = vec![term];
    while let Some(term) = todo.pop() {
        if let SExprKind::List(items) = &term.kind {
            if let [head, _, attributes @ ..] = items.as_slice() {
                for pair in attributes
                    .chunks_exact(2)
                    .filter(|_| atom(head) == Some("!"))
                {
                    if matches!(&pair[0].kind, SExprKind::Atom(t) if t.kind == TokenKind::Keyword && t.text == ":named")
                        && atom(&pair[1]).is_some_and(|name| names.contains(name))
                    {
                        return true;
                    }
                }
            }
            todo.extend(items);
        }
    }
    false
}

fn quantified(term: &SExpr) -> bool {
    let mut todo = vec![term];
    while let Some(term) = todo.pop() {
        if let SExprKind::List(items) = &term.kind {
            if let Some(witness) = store_exists(term) {
                todo.extend([witness.array, witness.base, witness.index]);
                continue;
            }
            if matches!(items.first().map(|head| &head.kind), Some(SExprKind::Atom(token))
                if token.kind == TokenKind::Reserved && matches!(token.text.as_str(), "forall" | "exists"))
            {
                return true;
            }
            todo.extend(items);
        }
    }
    false
}

pub(super) struct StoreExists<'a> {
    pub(super) sort: &'a SExpr,
    pub(super) array: &'a SExpr,
    pub(super) base: &'a SExpr,
    pub(super) index: &'a SExpr,
}

pub(super) fn store_exists(term: &SExpr) -> Option<StoreExists<'_>> {
    let [quantifier, bindings, body] = list(term)? else {
        return None;
    };
    if super::term::reserved(quantifier) != Some("exists") {
        return None;
    }
    let [binding] = list(bindings)? else {
        return None;
    };
    let [name, sort] = list(binding)? else {
        return None;
    };
    let SExprKind::Atom(name) = &name.kind else {
        return None;
    };
    if !matches!(name.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
        return None;
    }
    let [equal, left, right] = list(body)? else {
        return None;
    };
    if !matches!(&equal.kind, SExprKind::Atom(t) if t.kind == TokenKind::SimpleSymbol && t.text == "=")
    {
        return None;
    }
    for (array, update) in [(left, right), (right, left)] {
        let Some([store, base, index, value]) = list(update) else {
            continue;
        };
        if !matches!(&store.kind, SExprKind::Atom(t) if t.kind == TokenKind::SimpleSymbol && t.text == "store")
            || !matches!(&value.kind, SExprKind::Atom(t) if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) && t.text == name.text)
        {
            continue;
        }
        let mut pending = vec![array, base, index];
        let mut occurs = false;
        while let Some(term) = pending.pop() {
            match &term.kind {
                SExprKind::Atom(t) if t.text == name.text => {
                    occurs = true;
                    break;
                }
                SExprKind::List(items) => pending.extend(items),
                _ => {}
            }
        }
        if !occurs {
            return Some(StoreExists {
                sort,
                array,
                base,
                index,
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reader::{FormReader, ReadOutcome};

    fn commands(source: &str) -> Vec<SExpr> {
        let mut reader = FormReader::new("test");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        commands
    }

    fn prepare_source(source: &str) -> Result<Vec<Vec<SExpr>>, String> {
        prepare(&[commands(source)], &HashSet::new(), false)
    }

    #[test]
    fn definition_projection_keeps_quantifiers_and_all_assertion_occurrences() {
        let levels = vec![commands(
            "(define-fun dead () Int 0)(declare-const a Int)
            (assert (forall ((x Int)) (= x a)))(assert (= a a))(assert (= a a))",
        )];
        let projected = prepare_definitions(&levels, &HashSet::new(), false);
        assert_eq!(projected[0], levels[0][1..]);
        assert!(prepare_if_ground(&levels, &HashSet::new(), false)
            .unwrap()
            .is_none());
        let checked = super::super::projected_definitions(
            &levels,
            &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(checked, projected);
    }

    #[cfg(feature = "certify")]
    #[test]
    fn corrupted_definition_projection_cannot_publish_unsat() {
        use super::super::binding::projection::tamper;
        use crate::query::CheckLimits;
        use crate::reader::Syntax;
        use crate::script_route::{Decision, ScriptDriver};
        use std::rc::Rc;
        struct Restore;
        impl Drop for Restore {
            fn drop(&mut self) {
                tamper::set(None);
            }
        }
        fn corrupt(levels: &mut [Vec<SExpr>]) {
            *levels[0].last_mut().unwrap() = commands("(assert false)").remove(0);
        }
        let mut driver = crate::script_route::equality::Driver::new("AUFBVDTNIRA").unwrap();
        let text = format!(
            "(define-fun dead () Bool {}true{})(assert (forall ((x Int)) (= x x)))",
            "(and true ".repeat(256),
            ")".repeat(256),
        );
        let control = Rc::new(crate::check_control::CheckControl::new(
            &CheckLimits::default(),
        ));
        for command in commands(&text) {
            let syntax = Syntax::from_tree(&command);
            driver.command(syntax.root(), &control).unwrap();
        }
        assert_eq!(
            driver.check(Rc::clone(&control)).unwrap(),
            Decision::Unknown
        );
        let _restore = Restore;
        tamper::set(Some(corrupt));
        assert_eq!(
            driver.check(Rc::clone(&control)).unwrap(),
            Decision::Unknown
        );
        assert!(
            super::super::projected_definitions(&[commands(&text)], &control)
                .err()
                .unwrap()
                .contains("source binding")
        );
    }

    #[test]
    fn global_labels_are_reached_after_their_callers() {
        for called in ["p", "true"] {
            let levels = vec![commands(&format!(
                "(define-fun p () Bool q)\
                 (assert (or true (! (forall ((x Int)) false) :named q)))\
                 (assert {called})"
            ))];
            let result = prepare(&levels, &HashSet::from([1]), false);
            if called == "p" {
                assert_eq!(result.err(), Some("a live quantifier".into()));
            } else {
                assert_eq!(result.unwrap()[0].len(), 1);
            }
        }
    }

    #[test]
    fn every_retained_command_reaches_quantified_definition_dependencies() {
        for command in [
            "(define-fun-rec use () Bool p)",
            "(define-funs-rec ((use () Bool)) (p))",
            "(define-const use Bool p)",
            "(get-value (p))",
        ] {
            assert_eq!(
                prepare_source(&format!(
                    "(define-fun p () Bool (forall ((x Int)) false)){command}"
                ))
                .err(),
                Some("a live quantifier".into()),
                "{command}"
            );
        }
    }

    #[test]
    fn direct_quantifiers_do_not_enter_ground_preparation() {
        for quantifier in ["forall", "exists"] {
            assert_eq!(
                prepare_source(&format!("(assert ({quantifier} ((x Int)) false))")).err(),
                Some("a live quantifier".into())
            );
        }
    }

    #[test]
    fn called_definitions_reach_quantifiers_transitively() {
        assert_eq!(
            prepare_source(
                "(define-fun p ((x Int)) Bool (forall ((y Int)) (= x y)))\
                 (define-fun q () Bool (p 0))(assert q)"
            )
            .err(),
            Some("a live quantifier".into())
        );
        assert_eq!(
            prepare_source(
                "(define-fun q () Bool (p 0))\
                 (define-fun p ((x Int)) Bool (forall ((y Int)) (= x y)))(assert q)"
            )
            .err(),
            Some("a live quantifier".into())
        );
    }

    #[test]
    fn bound_names_do_not_reach_shadowed_definitions() {
        for body in [
            "(let ((p true)) p)",
            "(let ((p true)) (let ((p p)) p))",
            "(id true)",
        ] {
            let source = format!(
                "(define-fun p () Bool (forall ((x Int)) false))\
                 (define-fun id ((p Bool)) Bool p)(assert {body})"
            );
            assert!(prepare_source(&source).is_ok(), "{body}");
        }
        assert_eq!(
            prepare_source(
                "(define-fun p () Bool (forall ((x Int)) false))\
                 (assert (let ((p true) (q p)) q))"
            )
            .err(),
            Some("a live quantifier".into())
        );
    }

    #[test]
    fn named_quantified_assertions_stay_live() {
        assert_eq!(
            prepare_source("(assert (! (forall ((x Int)) false) :named q))").err(),
            Some("a live quantifier".into())
        );
    }

    #[test]
    fn labels_can_reach_definition_bodies() {
        assert_eq!(
            prepare_source(
                "(define-fun p () Bool (! (forall ((x Int)) false) :named q))(assert q)"
            )
            .err(),
            Some("a live quantifier".into())
        );
    }

    #[test]
    fn unused_definitions_are_omitted_and_empty_lists_are_safe() {
        let levels = prepare_source(
            "(define-fun p () Bool (forall ((x Int)) false))\
             (define-fun q () Bool p)(assert true)(declare-fun f () Int)",
        )
        .unwrap();
        assert_eq!(levels[0].len(), 2);
        assert!(prepare_source("(assert ())").is_ok());
        assert!(prepare_source("(define-fun p () Bool ())(assert true)").is_ok());
        assert!(prepare_source("(declare-fun |forall| (Int) Bool)(assert (|forall| 0))").is_ok());
    }
}

#[cfg(test)]
mod declaration_tests {
    use super::*;
    use crate::reader::{FormReader, ReadOutcome};

    fn commands(source: &str) -> Vec<SExpr> {
        let mut reader = FormReader::new("ground declarations");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut result = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            result.push(form.to_sexpr());
        }
        result
    }

    #[test]
    fn only_unused_boolean_argument_functions_are_projected_when_enabled() {
        let levels = vec![commands(
            "(declare-fun unused (Bool) Int)(declare-fun x () Int)(declare-fun value () Int)\
             (declare-fun outside (Other) Int)(assert (= x 0))",
        )];
        let ordinary = prepare(&levels, &HashSet::new(), false).unwrap();
        assert_eq!(ordinary[0].len(), 5);
        let projected = prepare(&levels, &HashSet::new(), true).unwrap();
        assert_eq!(projected[0], levels[0][1..]);
    }

    #[test]
    fn declaration_dependencies_follow_definitions_and_labels() {
        for text in [
            "(declare-fun f (Bool) Int)(assert (= (f true) 0))",
            "(declare-fun f (Bool) Int)(define-fun p () Bool (= (f true) 0))(assert p)",
            "(declare-fun f (Bool) Int)(assert (! (= (f true) 0) :named p))(assert p)",
        ] {
            let levels = vec![commands(text)];
            assert_eq!(prepare(&levels, &HashSet::new(), true).unwrap(), levels);
        }
    }
}
