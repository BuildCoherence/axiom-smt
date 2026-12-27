//! Necessary instances of quantified array updates. The suggested row
//! need not undo a store. It only has to be a well-sorted term at the
//! binder, since the source model satisfies every universal instance.

use super::super::UnsatEvidenceLevel;
use super::*;
use std::collections::BTreeMap;

fn row(sort: &SExpr) -> bool {
    matches!(list(sort), Some([a,i,v]) if atom(a)==Some("Array") &&
        atom(i)==Some("Int") && atom(v)==Some("Int"))
}

fn name(form: &SExpr) -> Option<&str> {
    symbol(form).filter(|s| {
        !matches!(
            *s,
            "true" | "false" | "and" | "or" | "not" | "select" | "store" | "Int" | "Array"
        )
    })
}

#[derive(Default)]
struct Hints<'a> {
    aliases: HashMap<&'a str, &'a SExpr>,
    stores: HashMap<&'a str, (&'a SExpr, &'a SExpr)>,
}

impl<'a> Hints<'a> {
    // Alias and store names are hints only. Shadowing may change which
    // index we try, but cannot change the declared sort of a table.
    fn collect(
        &mut self,
        assertion: &'a SExpr,
        tables: &[&SExpr],
        control: &CheckControl,
    ) -> Option<()> {
        let mut pending = vec![assertion];
        while let Some(form) = pending.pop() {
            control.poll().ok()?;
            match &form.kind {
                SExprKind::Atom(t)
                    if matches!(t.kind, TokenKind::QuotedSymbol | TokenKind::Keyword) =>
                {
                    return None
                }
                SExprKind::Atom(_) => (),
                SExprKind::List(items) => {
                    pending.extend(items);
                    match items.as_slice() {
                        [head, bindings, _]
                            if matches!(reserved(head), Some("let" | "exists" | "forall")) =>
                        {
                            for binding in list(bindings)? {
                                let [key, value] = list(binding)? else {
                                    return None;
                                };
                                let key = name(key)?;
                                if tables.iter().any(|t| symbol(t) == Some(key)) {
                                    return None;
                                }
                                if reserved(head) == Some("let") {
                                    self.aliases.insert(key, value);
                                }
                            }
                        }
                        [head, base, key, value] if atom(head) == Some("store") => {
                            if let Some(v) = symbol(value) {
                                self.stores.insert(v, (base, key));
                            }
                        }
                        _ => (),
                    }
                }
            }
        }
        Some(())
    }

    fn resolve(&self, mut expr: &'a SExpr) -> Option<&'a SExpr> {
        for _ in 0..16 {
            let Some(alias) = symbol(expr).and_then(|n| self.aliases.get(n)) else {
                return Some(expr);
            };
            expr = alias;
        }
        None
    }

    fn index(&self, expr: &'a SExpr, depth: usize) -> Option<SExpr> {
        if depth == 0 {
            return None;
        }
        let expr = self.resolve(expr)?;
        if matches!(expr.kind, SExprKind::Atom(_)) {
            return Some(expr.clone());
        }
        let [head, array, i] = list(expr)? else {
            return None;
        };
        if atom(head) != Some("select") {
            return None;
        }
        Some(application(
            expr,
            "select",
            vec![self.index(array, depth - 1)?, self.index(i, depth - 1)?],
        ))
    }

    fn suggestion(&self, key: &str, tables: &[&SExpr]) -> Option<SExpr> {
        let &(mut base, i) = self.stores.get(key)?;
        for _ in 0..32 {
            base = self.resolve(base)?;
            if let Some([h, b, _, _]) = list(base) {
                if atom(h) != Some("store") {
                    return None;
                }
                base = b;
                continue;
            }
            let table = tables.iter().find(|t| symbol(t) == symbol(base))?;
            return Some(application(
                base,
                "select",
                vec![(**table).clone(), self.index(i, 6)?],
            ));
        }
        None
    }
}

struct Instance<'a> {
    tables: &'a [&'a SExpr],
    hints: Hints<'a>,
    control: &'a CheckControl,
    used: bool,
}

impl Instance<'_> {
    fn weaken(&mut self, form: &SExpr, positive: bool, depth: usize) -> Option<SExpr> {
        self.control.poll().ok()?;
        if depth > 96 {
            return None;
        }
        let Some([head, args @ ..]) = list(form) else {
            return Some(form.clone());
        };
        let child = depth + 1;
        match (atom(head)?, args) {
            ("not", [body]) => Some(application(
                form,
                "not",
                vec![self.weaken(body, !positive, child)?],
            )),
            (op @ ("or" | "and"), _) => {
                let terms = args
                    .iter()
                    .map(|x| self.weaken(x, positive, child))
                    .collect::<Option<_>>()?;
                Some(application(form, op, terms))
            }
            ("let", [bindings, body]) => Some(application(
                form,
                "let",
                vec![bindings.clone(), self.weaken(body, positive, child)?],
            )),
            (op @ ("forall" | "exists"), [bindings, body]) => {
                let mut names = HashSet::new();
                let mut values = Vec::new();
                for binding in list(bindings)? {
                    let [key, sort] = list(binding)? else {
                        return None;
                    };
                    let n = name(key)?;
                    if !names.insert(n) {
                        return None;
                    }
                    let zero = || token(key, TokenKind::Numeral, "0");
                    let value = if row(sort) {
                        let first = *self.tables.first()?;
                        self.hints.suggestion(n, self.tables).unwrap_or_else(|| {
                            application(key, "select", vec![first.clone(), zero()])
                        })
                    } else if atom(sort) == Some("Int") {
                        zero()
                    } else {
                        return None;
                    };
                    values.push(sequence(binding, vec![key.clone(), value]));
                }
                let body = self.weaken(body, positive, child)?;
                let instance = application(form, "let", vec![sequence(bindings, values), body]);
                if (op == "forall") == positive {
                    self.used = true;
                    Some(instance)
                } else {
                    // The opposite polarity cannot be instantiated this way.
                    // Retain its body for sort checking only.
                    let (join, neutral) = if positive {
                        ("or", "true")
                    } else {
                        ("and", "false")
                    };
                    Some(application(
                        form,
                        join,
                        vec![token(form, TokenKind::SimpleSymbol, neutral), instance],
                    ))
                }
            }
            _ => Some(form.clone()),
        }
    }
}

// A read of an arbitrary row often fails replay only because the model
// equated two unconstrained indices. Try separating those indices once.
// These constraints are guesses. Only a model can escape this search.
fn separate_indices(
    commands: &[SExpr],
    instances: Vec<Vec<SExpr>>,
    control: &Rc<CheckControl>,
) -> Option<PrintedModel> {
    let mut integers = HashSet::new();
    let mut pairs = BTreeMap::new();
    for command in commands {
        let body = match list(command)? {
            [head, key, .., sort]
                if matches!(reserved(head), Some("declare-const" | "declare-fun")) =>
            {
                if atom(sort) == Some("Int") {
                    integers.insert(symbol(key)?);
                }
                continue;
            }
            [head, body] if reserved(head) == Some("assert") => body,
            _ => return None,
        };
        let mut pending = vec![body];
        while let Some(term) = pending.pop() {
            control.poll().ok()?;
            let Some(items) = list(term) else { continue };
            pending.extend(items);
            let [head, base, read] = items else { continue };
            if atom(head) != Some("select") {
                continue;
            }
            let Some(i) = symbol(read).filter(|s| integers.contains(s)) else {
                continue;
            };
            let mut array = base;
            for _ in 0..16 {
                let Some([op, source, write, _]) = list(array) else {
                    break;
                };
                if atom(op) != Some("store") {
                    break;
                }
                array = source;
                if let Some(j) = symbol(write).filter(|s| *s != i && integers.contains(s)) {
                    let pair = if i < j { (read, write) } else { (write, read) };
                    pairs.insert((i.min(j), i.max(j)), pair);
                    if pairs.len() > 32 {
                        return None;
                    }
                }
            }
        }
    }
    if pairs.is_empty() {
        return None;
    }
    let mut retry = Driver::new("QF_ALIA")?;
    retry.levels = instances;
    for (a, b) in pairs.into_values() {
        let guard = application(a, "distinct", vec![a.clone(), b.clone()]);
        retry.levels[0].push(application(a, "assert", vec![guard]));
    }
    if !matches!(retry.check(control.clone()), Ok(Decision::Sat)) {
        return None;
    }
    let model = retry.model.take()?;
    judge::array_quantifiers::check(commands, &model.0, control)?;
    Some(model)
}

pub(in crate::script_route::ufla) fn candidate(
    source: &Driver,
    control: &Rc<CheckControl>,
) -> Option<Result<PrintedModel, UnsatEvidenceLevel>> {
    let [commands] = source.levels.as_slice() else {
        return None;
    };
    if source.cores || source.defer_sort_checks || !source.global_names.is_empty() {
        return None;
    }
    let mut trial = Driver::new("QF_ALIA")?;
    let mut tables = Vec::new();
    let mut used = false;
    for command in commands {
        control.poll().ok()?;
        let next = match list(command)? {
            [head, key, args @ .., sort]
                if matches!((reserved(head), args), (Some("declare-const"), []))
                    || matches!((reserved(head),args), (Some("declare-fun"), [a]) if matches!(&a.kind,SExprKind::List(v) if v.is_empty())) =>
            {
                name(key)?;
                if matches!(list(sort),Some([a,i,v]) if atom(a)==Some("Array") && atom(i)==Some("Int") && row(v))
                {
                    tables.push(key);
                }
                command.clone()
            }
            [head, body] if reserved(head) == Some("assert") => {
                let mut hints = Hints::default();
                hints.collect(body, &tables, control)?;
                let mut builder = Instance {
                    tables: &tables,
                    hints,
                    control,
                    used: false,
                };
                let body = builder.weaken(body, true, 0)?;
                used |= builder.used;
                application(command, "assert", vec![body])
            }
            _ => return None,
        };
        trial.levels[0].push(next);
    }
    if !used || tables.is_empty() {
        return None;
    }
    let level = UnsatEvidenceLevel::Lemma;
    match trial.check_at(control.clone(), level).ok()? {
        Decision::Unsat => {
            control.poll().ok()?;
            trial.unsat_level?.satisfies(level).then_some(Err(level))
        }
        Decision::Sat => {
            let model = trial.model.take()?;
            if judge::array_quantifiers::check(commands, &model.0, control).is_some() {
                Some(Ok(model))
            } else {
                separate_indices(commands, trial.levels, control).map(Ok)
            }
        }
        Decision::Unknown => None,
    }
}
